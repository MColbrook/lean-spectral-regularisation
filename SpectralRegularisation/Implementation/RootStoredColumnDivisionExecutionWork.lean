module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionStartWork
public import SpectralRegularisation.Implementation.RootStoredColumnDivisionKernelWork
public import SpectralRegularisation.Implementation.RootStoredColumnDivisionSetStageWork
public import SpectralRegularisation.Implementation.RootStoredColumnDivisionGeometryWork

@[expose] public section

/-! The two rectangular transpositions convert the original column index into
the physical row index used by the checked row divider. The outer chain
charges the four argument blocks and every transfer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

theorem program_correct (rows cols source factors : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hInputs : Inputs rows cols source factors initial)
    (hSource : source+2*(rows*cols) ≤ initial.indices 31)
    (hFactors : factors+2*cols ≤ initial.indices 31)
    (hPositive : ∀ j : Fin cols,0 < initial.memory (factors+2*j.val)) :
    ∃ ticks final,execute program ticks initial=some final ∧ Halted program final ∧
      ticks ≤ clock rows cols ∧ ticks ≤ 400*(rows+1)*(cols+1) ∧
      Result rows cols source factors initial final := by
  let F:=initial.indices 31
  let T:=F+2*cols
  let G:=outputBase rows cols F
  obtain ⟨a,heA,hhA,hcA,hfA,hmA,hiA⟩:=initial_stage rows cols source factors initial hInputs
  obtain ⟨tb,b,heB,hhB,htB,hB⟩:=transpose_stage rows cols source factors rows cols source T
    initial a hcA hfA hiA (first_separated _ _ _ _ hSource) (by dsimp [T,F];omega)
    (by dsimp [T,F,endBase,outputBase];nlinarith)
  let c:=run rowAssignments {b with pc:=0}
  obtain ⟨heC,hhC,hcC,hfC,hmC⟩:=setter_stage rowAssignments (by simp) hB.cache hB.frame
  have hbc : Cache rows cols source factors initial {b with pc:=0} :=
    cache_transfer hB.cache (fun _ _=>rfl)
  obtain ⟨td,d,heD,hhD,htD,hcD,hfD,hwD⟩:=divide_stage rows cols source factors initial c
    hcC hfC (row_inputs hbc) hFactors hPositive
  let e:=run transposeAssignments {d with pc:=0}
  obtain ⟨heE,hhE,hcE,hfE,hmE⟩:=setter_stage transposeAssignments (by simp) hcD hfD
  have hdc : Cache rows cols source factors initial {d with pc:=0} :=
    cache_transfer hcD (fun _ _=>rfl)
  obtain ⟨tf,f,heF,hhF,htF,hF⟩:=transpose_stage rows cols source factors cols rows T G
    initial e hcE hfE (transpose_inputs hdc) (second_separated _ _ _)
    (by dsimp [G,F,outputBase];omega) (by dsimp [G,F,endBase,outputBase];nlinarith)
  let g:=run restoreAssignments {f with pc:=0}
  obtain ⟨heG,hhG,hcG,hfG,hmG⟩:=setter_stage restoreAssignments (by simp) hF.cache hF.frame
  have hfc : Cache rows cols source factors initial {f with pc:=0} :=
    cache_transfer hF.cache (fun _ _=>rfl)
  obtain ⟨h0,h1,h2,hbits,h31,hmeta⟩:=restore_values hfc
  have hResult : Result rows cols source factors initial g := by
    refine ⟨hcG.output,hcG.temporary,hcG.finish,h31,?_,h0,h1,h2,hbits,hmeta,
      fun i hi h1 h2=>hfG.indices i ⟨hi,h1,h2⟩,?_,?_,hcG.inputs⟩
    · intro i j
      have w1:=hB.words j i
      have w2:=hwD j i
      have w3:=hF.words i j
      change c.memory=b.memory at hmC
      change e.memory=d.memory at hmE
      change g.memory=f.memory at hmG
      change NLAPolynomialDegree.readComplex b.memory T (j.val*rows+i.val)=_ at w1
      change NLAPolynomialDegree.readComplex d.memory T (j.val*rows+i.val)=
        NLAPolynomialDegree.readComplex c.memory T (j.val*rows+i.val)/_ at w2
      rw [hmA] at w1
      rw [hmC,w1] at w2
      rw [hmE,w2] at w3
      have hg : g.indices 125022=G := hcG.output
      rw [hg,hmG]
      exact w3
    · exact hfG.reals
    · intro x hx
      apply hfG.memory x
      change g.indices 31=endBase rows cols F at h31
      rwa [h31] at hx
  let ticks:=40+1+(tb+1+(4+1+(td+1+(4+1+(tf+1+(25+1+0))))))
  have trace : ChainExecution sources initial ticks g :=
    .cons _ _ initial a g 40 _ heA hhA (.cons _ _ a b g tb _ heB hhB
      (.cons _ _ b c g 4 _ heC hhC (.cons _ _ c d g td _ heD hhD
      (.cons _ _ d e g 4 _ heE hhE (.cons _ _ e f g tf _ heF hhF
      (.cons _ [] f g g 25 0 heG hhG (.nil g)))))))
  have hex:=NLARootChargedChainEndpoint.chain_executes sources size (by simp [sources])
    initial g ticks hp trace
  have hb : ticks ≤ clock rows cols:=charged_total rows cols tb td tf htB htD htF
  exact ⟨ticks,{g with pc:=size},hex,program_halted _ rfl,hb,hb.trans (clock_bound _ _),
    result_output_pc hResult size⟩

end NLARootStoredColumnDivision
end

module

/- Attributed higher-client port of ReferenceCauchyPencilValuesRootWork; original guarded
source SHA256 a3a66cf9bc507e982e294a513db758933521de37a87c7f3605bf684f53f13d2e. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilValuesRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAFFTClientReferenceCauchyPencilKSMatrixFrames
open NLAFFTClientReferenceCauchyPencilValuesProgram NLAFFTClientReferenceCauchyPencilValuesCalls
open NLAFFTClientReferenceCauchyPencilValuesData

theorem callResult_memory (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).memory=s.memory := rfl

theorem callResult_pc (radix b next : Nat) (s : MachineState) :
    (callResult radix b next s).pc=address radix next := rfl

theorem cached_callResult (radix b next N k O : Nat) (s : MachineState)
    (h : Cached N k O s) : Cached N k O (callResult radix b next s) := by
  rcases h with ⟨a,b,c,d,e,f⟩
  exact ⟨a,b,c,d,e,f⟩

theorem returned_halted (radix : Nat) (s : MachineState) :
    Halted (valuesProgram radix) (prepared radix 3 4 returnAssignments s) := by
  apply NLAFFTClientReferenceCauchyPencilValuesCalls.program_halted
  exact NLAFFTClientReferenceCauchyPencilValuesData.prepared_pc radix 3 4 returnAssignments s

structure Output (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (valuesProgram radix) ticks initial=some final
  halted : Halted (valuesProgram radix) final
  count : final.indices 0=samples n
  size : final.indices 1=k
  output : final.indices 15=outputBase radix n k B
  outputEnd : final.indices 16=outputBase radix n k B+2*samples n
  frontier : final.indices 17=finalEnd radix n k B
  peak : final.indices 18=finalEnd radix n k B
  values : ∀j,j < samples n →
    readComplex final.memory (outputBase radix n k B) j=
      pencilValue n k lambda K L R j initial.memory
  memory : ∀x,x < B ∨ finalEnd radix n k B≤x → final.memory x=initial.memory x
  indices : ∀i,48800≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilValuesProgram.clock radix n k

theorem valuesProgram_correct (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i,i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,Output radix n k lambda K L R B ticks s final := by
  obtain ⟨tp,args,hpre⟩:=NLAFFTClientReferenceCauchyPencilValuesPrefix.prefix_correct
    radix n k lambda K L R B hRadix s hp hn hk hlambda hK hL hR hB
    hLambda hKs hLs hRs hNorm
  have hTableSep : productEnd n k B+2*(samples n*k*k)≤outputBase radix n k B := by
    have h:=tableEnd_gap radix n k B
    unfold outputBase
    nlinarith [Nat.zero_le (k*k)]
  have hP0Sep : p0Base n k (productEnd n k B)+2*samples n≤outputBase radix n k B := by
    have h:=p0End_before_tableEnd radix n k B
    unfold outputBase
    omega
  let start : MachineState:={args with pc:=0}
  obtain ⟨ts,res,he,hh,hBound,hw,hm,hi,hr⟩:=
    NLAReferenceCauchyPencilDeterminantSweep.sweepProgram_correct
      (samples n) k (productEnd n k B) (p0Base n k (productEnd n k B))
      (outputBase radix n k B) (arenaBase radix n k B) start rfl
      hpre.count hpre.size hpre.table hpre.p0 hpre.output hpre.arena
      hTableSep hP0Sep (by rfl)
  let done:=callResult radix 2 3 res
  have hSweep : execute (valuesProgram radix) (ts+1) args=some done :=
    execute_call radix 2 3 NLAReferenceCauchyPencilDeterminantSweep.sweepProgram
      (by decide) rfl args res hpre.pc ts he hh
  have hCache : Cached (samples n) k (outputBase radix n k B) done :=
    cached_callResult radix 2 3 _ _ _ res
      (cached_transfer _ _ _ args res hpre.cache hi)
  let final:=prepared radix 3 4 returnAssignments done
  have hReturn : execute (valuesProgram radix) 7 done=some final :=
    setup_execution radix 3 4 returnAssignments (by decide) rfl done
      (callResult_pc radix 2 3 res)
  obtain ⟨h0,h1,h15,h16,h17,h18⟩:=return_values radix _ _ _ done hCache
  have hMemFinal : final.memory=res.memory :=
    (prepared_memory radix 3 4 returnAssignments done).trans (callResult_memory radix 2 3 res)
  have hBase : B≤outputBase radix n k B := by
    have h:=tableEnd_ge_base radix n k B
    unfold outputBase
    omega
  refine ⟨tp+ts+8,final,?_⟩
  constructor
  · rw [show tp+ts+8=tp+((ts+1)+7) by omega,
      execute_add,hpre.execution,Option.bind_some,
      execute_add,hSweep,Option.bind_some]
    exact hReturn
  · exact returned_halted radix done
  · exact h0
  · exact h1
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · intro j hj
    rw [hMemFinal,hw j hj]
    exact hpre.values j hj
  · intro x hx
    rw [hMemFinal]
    have hBoth : (x < outputBase radix n k B ∨ outputBase radix n k B+2*samples n≤x) ∧
        (x < arenaBase radix n k B ∨ arenaBase radix n k B+2*k*k≤x) := by
      rcases hx with hb|hf
      · constructor
        · exact Or.inl (by omega)
        · exact Or.inl (by unfold arenaBase;omega)
      · constructor
        · exact Or.inr (by unfold finalEnd arenaBase at hf;omega)
        · exact Or.inr hf
    have hOld : x < B ∨ outputBase radix n k B≤x := by
      rcases hx with hb|hf
      · exact Or.inl hb
      · exact Or.inr (by unfold finalEnd arenaBase at hf;omega)
    exact (hm x hBoth.1 hBoth.2).trans (hpre.memory x hOld)
  · intro i hri
    exact (setting_high radix 3 4 returnAssignments done (Or.inr rfl) i hri).trans
      ((hi i (by omega)).trans (hpre.indices i hri))
  · intro i hri
    exact (congrFun (prepared_reals radix 3 4 returnAssignments done) i).trans
      ((hr i hri).trans (hpre.reals i hri))
  · have htp:=hpre.clock
    unfold NLAFFTClientReferenceCauchyPencilValuesProgram.clock
    omega

end NLAFFTClientReferenceCauchyPencilValuesRoot

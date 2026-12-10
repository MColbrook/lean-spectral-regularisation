module

public import SpectralRegularisation.Implementation.RootFinalStoredArithmeticWork
public import SpectralRegularisation.Implementation.RootFinalStoredPackingWork

@[expose] public section

/-! One fixed output program with the exact Challenge decoder. For every
admissible arrangement of the live input arrays its work is bounded by
a single constant times n³. No inverse, perturbation or output word is
supplied as a formal witness beyond the matrices explicitly read. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalStoredOutput
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLARootFinalAssemblyViews
  NLANaturalIndexCode NLABalancedRecoveryStageSequence

def finishProgram (p : Program) := sequenceProgram (arithmeticProgram p) packProgram
def outputProgram (p : Program) := sequenceProgram (program setup) (finishProgram p)

theorem physical_output {q R : ℕ} {C : ℝ} {p : Program}
    (spec : NLAExternalUniformMatrixBackend.StandaloneSpec p q R 3 C)
    (s : MachineState) (pc : s.pc=0) (g : Layout) (layout : Layout.input s=g) (live : Live g) :
    ∃ t f,execute (outputProgram p) t s=some f ∧ Halted (outputProgram p) f ∧
      (t:ℝ) ≤ 19+arithmeticClock g C+packClock g ∧
      (decodeOutput g.n f.memory).perturbation=
        readMatrix s.memory g.x g.n*diagonal (fun i : Fin g.n=>readComplex s.memory g.z i.val)*
        readMatrix s.memory g.w g.n-readMatrix s.memory g.a g.n ∧
      (decodeOutput g.n f.memory).eigenvalues=(fun i : Fin g.n=>readComplex s.memory g.z i.val) ∧
      (decodeOutput g.n f.memory).eigenbasis=readMatrix s.memory g.x g.n ∧
      (decodeOutput g.n f.memory).inverseEigenbasis=readMatrix s.memory g.w g.n := by
  let a:=run setup s
  let a0:={a with pc:=0}
  have bk:=setup_book s
  rw [layout] at bk
  have ba : Book g a0:=bk.transfer (fun _ _=>rfl)
  have ea:=program_correct setup s pc
  have mem : a0.memory=s.memory:=run_memory setup s
  obtain ⟨u,b,hb,evalue⟩:=compute_perturbation spec a0 rfl ba live
  let b0:={b with pc:=0}
  have bb : Book g b0:=ba.transfer hb.idx
  obtain ⟨v,c,ec,hc,ct,de,dz,dx,dw⟩:=pack_fields b0 rfl bb live
  have seq:=execute_sequence (arithmeticProgram p) packProgram a0 b c u v hb.run hb.halt ec
  have sh:=halted_sequence (arithmeticProgram p) packProgram c hc
  have out:=execute_sequence (program setup) (finishProgram p) s a (relocateState (arithmeticProgram p).length c)
    17 (u+1+v) ea.1 ea.2.1 seq
  have zv:=readVector_below_frame g.n g.z g.front a0.memory b0.memory live.z hb.mem
  have xv:=readMatrix_below_frame g.n g.x g.front a0.memory b0.memory live.x hb.mem
  have wv:=readMatrix_below_frame g.n g.w g.front a0.memory b0.memory live.w hb.mem
  rw [mem] at zv xv wv evalue
  refine ⟨_,_,out,halted_sequence (program setup) (finishProgram p) _ sh,?_,de.trans evalue,
    dz.trans zv,dx.trans xv,dw.trans wv⟩
  have ha:=hb.clock
  have hv : (v:ℝ) ≤ packClock g:=by exact_mod_cast ct
  push_cast;linarith

theorem output_clock_cubic (g : Layout) (C : ℝ) (hC : 0<C) (hn : 1≤g.n) :
    19+arithmeticClock g C+packClock g ≤ (10000+2*C)*(g.n:ℝ)^3 := by
  have h : (1:ℝ) ≤ g.n:=by exact_mod_cast hn
  have e : max 1 g.n=g.n:=max_eq_right hn
  simp only [arithmeticClock,packClock,Layout.square,Layout.count,Layout.vector,e]
  push_cast
  simp only [Real.rpow_ofNat]
  nlinarith only [h,sq_nonneg (g.n:ℝ),mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (g.n:ℝ)),
    mul_nonneg (sub_nonneg.mpr h) (show 0≤(g.n:ℝ) from by positivity),
    mul_nonneg (sub_nonneg.mpr h) (show 0≤(g.n:ℝ)+1 from by positivity)]

theorem exists_output_program :
    ∃ (out : Program) (D : ℝ), 0 < D ∧ ∀ (s : MachineState) (g : Layout), s.pc=0 → Layout.input s=g →
      Live g → 1 ≤ g.n →
      ∃ t f,execute out t s=some f ∧ Halted out f ∧ (t:ℝ) ≤ D*(g.n:ℝ)^3 ∧
        (decodeOutput g.n f.memory).perturbation=
          readMatrix s.memory g.x g.n*diagonal (fun i : Fin g.n=>readComplex s.memory g.z i.val)*
          readMatrix s.memory g.w g.n-readMatrix s.memory g.a g.n ∧
        (decodeOutput g.n f.memory).eigenvalues=(fun i : Fin g.n=>readComplex s.memory g.z i.val) ∧
        (decodeOutput g.n f.memory).eigenbasis=readMatrix s.memory g.x g.n ∧
        (decodeOutput g.n f.memory).inverseEigenbasis=readMatrix s.memory g.w g.n := by
  obtain ⟨q,R,p,ω,_,hω,C,hC,sp,_⟩:=NLAExternalUniformMatrixBackend.exists_fixed_program_below_238
  have cubic : NLAExternalUniformMatrixBackend.StandaloneSpec p q R 3 C := by
    intro n a b out s pc hn ha hb ho
    obtain ⟨t,f,ex,hh,fp,val,ct,mem,idx,reg⟩:=sp n a b out s pc hn ha hb ho
    refine ⟨t,f,ex,hh,fp,val,ct.trans (mul_le_mul_of_nonneg_left ?_ hC.le),mem,idx,reg⟩
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (le_max_left 1 n)
    · linarith
  refine ⟨outputProgram p,10000+2*C,by positivity,?_⟩
  intro s g pc input live hn
  obtain ⟨t,f,ex,hh,ct,hE,hz,hx,hw⟩:=physical_output cubic s pc g input live
  exact ⟨t,f,ex,hh,ct.trans (output_clock_cubic g C hC hn),hE,hz,hx,hw⟩

end NLARootFinalStoredOutput
end

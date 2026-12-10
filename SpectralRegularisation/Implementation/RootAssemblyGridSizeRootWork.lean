module


public import SpectralRegularisation.Implementation.RootAssemblyCountedScanWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def sqrtStart : Program := [.indexLiteral 80 0 1,.indexLiteral 81 1 2,.indexLiteral 82 1 3,.indexLiteral 84 0 4,.halt]
def sqrtBody : Program := [.indexMul 83 80 80 1,.indexAdd 80 80 82 2,.indexBranchLT 83 114013 3 4,
  .indexAdd 81 80 84 4,.halt]
def sqrtLoop := NLARootAssemblyCountedScan.loopCode 80 114013 sqrtBody
def sqrtEnd : Program := [.indexToReal 90 81 1,.halt]
def sqrtProgram := sequenceProgram (sequenceProgram sqrtStart sqrtLoop) sqrtEnd

structure RootInv (s f : MachineState) (i : ℕ) : Prop where
  ctr : f.indices 80=i
  best : 1≤f.indices 81
  lower : (f.indices 81-1)^2<s.indices 114013
  upper : i≤f.indices 81 ∨ s.indices 114013≤(f.indices 81)^2
  one : f.indices 82=1
  zero : f.indices 84=0
  idx : ∀ j,j<80 ∨ 85≤j → f.indices j=s.indices j
  mem : f.memory=s.memory
  real : f.registers=s.registers

theorem sqrt_round {s f : MachineState} {i : ℕ} (h : RootInv s f i) :
    ∃ t g,execute sqrtBody t {f with pc:=0}=some g ∧ Halted sqrtBody g ∧ t≤4 ∧ RootInv s g (i+1) := by
  let v:=Function.update (Function.update f.indices 83 (i*i)) 80 (i+1)
  have size:=h.idx 114013 (by decide)
  by_cases lt : i*i<s.indices 114013
  · let g:={f with pc:=4,indices:=Function.update v 81 (i+1)}
    refine ⟨4,g,?_,rfl,by decide,?_,?_,?_,?_,?_,?_,?_,h.mem,h.real⟩
    · simp [sqrtBody,execute,step,g,v,h.ctr,h.one,h.zero,size,lt]
    · simp [g,v]
    · simp [g]
    · simpa [g,pow_two] using lt
    · simp [g]
    · simpa [g,v] using h.one
    · simpa [g,v] using h.zero
    · intro j hj;simp [g,v,show j≠80 by omega,show j≠81 by omega,show j≠83 by omega,h.idx j hj]
  · let g:={f with pc:=4,indices:=v}
    refine ⟨3,g,?_,rfl,by decide,?_,?_,?_,?_,?_,?_,?_,h.mem,h.real⟩
    · simp [sqrtBody,execute,step,g,v,h.ctr,h.one,size,lt]
    · simp [g,v]
    · simpa [g,v] using h.best
    · simpa [g,v] using h.lower
    · right
      rcases h.upper with small | done
      · have sq:=Nat.mul_le_mul small small
        simpa [g,v,pow_two] using (show s.indices 114013≤f.indices 81*f.indices 81 by omega)
      · simpa [g,v] using done
    · simpa [g,v] using h.one
    · simpa [g,v] using h.zero
    · intro j hj;simp [g,v,show j≠80 by omega,show j≠83 by omega,h.idx j hj]

theorem sqrt_run (s : MachineState) (he : 0<s.indices 114013) :
    ∃ t f,execute sqrtProgram t {s with pc:=0}=some f ∧ Halted sqrtProgram f ∧
      t≤6*s.indices 114013+8 ∧ Real.sqrt (s.indices 114013)≤f.registers 90 ∧
      f.registers 90≤2*Real.sqrt (s.indices 114013) ∧ f.memory=s.memory ∧
      (∀ j,j<80 ∨ 85≤j → f.indices j=s.indices j) ∧ (∀ j,j≠90 → f.registers j=s.registers j) := by
  let g:={s with pc:=4,indices:=Function.update (Function.update (Function.update (Function.update s.indices 80 0) 81 1) 82 1) 84 0}
  have start : execute sqrtStart 4 {s with pc:=0}=some g:=rfl
  have halt0 : Halted sqrtStart g:=rfl
  have inv : RootInv s g 0:=by
    refine ⟨by simp [g],by simp [g],by simpa [g] using he,by simp [g],by simp [g],by simp [g],?_,rfl,rfl⟩
    intro j hj;simp [g,show j≠80 by omega,show j≠81 by omega,show j≠82 by omega,show j≠84 by omega]
  obtain ⟨w,z,ez,hz,cw,iz⟩:=NLARootAssemblyCountedScan.bounded 80 114013 (s.indices 114013) 4 sqrtBody
    (fun i f=>RootInv s f i) (fun _ _ _ a=>⟨a.ctr,a.best,a.lower,a.upper,a.one,a.zero,a.idx,a.mem,a.real⟩)
    (fun _ _ a=>⟨a.ctr,a.idx 114013 (by decide)⟩) (fun _ _ _ a=>sqrt_round a)
    (s.indices 114013) 0 g (by simp) inv
  have e1:=execute_sequence sqrtStart sqrtLoop {s with pc:=0} g z 4 w start halt0 ez
  have h1:=halted_sequence sqrtStart sqrtLoop z hz
  let f:={z with pc:=1,registers:=Function.update z.registers 90 (z.indices 81:ℝ)}
  have ef : execute sqrtEnd 1 {z with pc:=0}=some f:=rfl
  have hf : Halted sqrtEnd f:=rfl
  have both:=execute_sequence (sequenceProgram sqrtStart sqrtLoop) sqrtEnd {s with pc:=0} _ f (4+1+w) 1 e1 h1 ef
  have below : s.indices 114013≤(z.indices 81)^2:=by
    rcases iz.upper with a | b
    · exact a.trans (by have p:=iz.best; nlinarith [Nat.mul_le_mul (le_refl (z.indices 81)) p])
    · exact b
  have pos : (1:ℝ)≤z.indices 81:=by exact_mod_cast iz.best
  have er : (1:ℝ)≤s.indices 114013:=by exact_mod_cast he
  have sq:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (s.indices 114013))
  have hs:=Real.sqrt_nonneg (s.indices 114013:ℝ)
  have bd : (s.indices 114013:ℝ)≤(z.indices 81:ℝ)^2:=by exact_mod_cast below
  have lo : ((z.indices 81:ℝ)-1)^2<(s.indices 114013:ℝ):=by
    have q : (((z.indices 81-1:ℕ):ℝ))^2<(s.indices 114013:ℝ):=by exact_mod_cast iz.lower
    simpa [Nat.cast_sub iz.best] using q
  refine ⟨_,_,both,halted_sequence _ _ _ hf,by omega,?_,?_,iz.mem,iz.idx,?_⟩
  · change Real.sqrt _≤Function.update z.registers 90 (z.indices 81:ℝ) 90
    rw [Function.update_self];nlinarith
  · change Function.update z.registers 90 (z.indices 81:ℝ) 90≤2*Real.sqrt _
    rw [Function.update_self]
    have one : 1≤Real.sqrt (s.indices 114013:ℝ):= by nlinarith
    nlinarith
  · intro j hj;change Function.update _ 90 _ j=_;rw [Function.update_of_ne hj,iz.real]

end NLARootAssemblyGridRadius
end

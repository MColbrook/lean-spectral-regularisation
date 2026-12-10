module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapSavedWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGapSpecWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def increment : Program := [.indexAdd 96 96 92 1,.halt]
def rowCode := sequenceProgram gapAndSave increment
def radiiCode := NLARootAssemblyCountedScan.loopCode 96 97 rowCode

def stable (j : ℕ) := j<91 ∨ j=95 ∨ j=97 ∨ 101≤j

def valueAt (s : MachineState) (k : ℕ) := readComplex s.memory (s.indices 40) k

structure Radii (s f : MachineState) (σ : ℕ→ℝ) (k : ℕ) : Prop where
  ctr : f.indices 96=k
  ix : ∀ j,stable j → f.indices j=s.indices j
  real : ∀ j,10≤j → f.registers j=s.registers j
  values : ∀ i : ℕ, i < k → ∃ tau : ℝ, σ i≤tau ∧ tau≤2*σ i ∧
    f.memory (s.indices 42+i)=max 1 (2*(s.indices 0:ℝ)*tau/s.registers 90)
  frame : ∀ j,j<s.indices 42 ∨ s.indices 42+k≤j → f.memory j=s.memory j

theorem radii_round {s f : MachineState} {k : ℕ} {σ : ℕ→ℝ} (h : Radii s f σ k)
    (lt : k < s.indices 97) (vBefore : s.indices 40+2*s.indices 97≤s.indices 42)
    (oldBefore : s.indices 95+2*s.indices 0≤s.indices 42) (tpos : 0<s.registers 90)
    (nears : Nearest (valueAt s k) (oldAt s) (s.indices 0) (σ k)) :
    ∃ t g,execute rowCode t {f with pc:=0}=some g ∧ Halted rowCode g ∧ t≤22*s.indices 0+27 ∧ Radii s g σ (k+1) := by
  have n:=h.ix 0 (by unfold stable;decide)
  have oldPtr:=h.ix 95 (by unfold stable;decide)
  have rptr:=h.ix 42 (by unfold stable;decide)
  have time:=h.real 90 (by decide)
  have eqV : keptAt f=valueAt s k:=by
    simp only [keptAt,valueAt,readComplex,h.ix 40 (by unfold stable;decide),h.ctr,h.frame _ (Or.inl (show s.indices 40+2*k<s.indices 42 by omega)),
      h.frame _ (Or.inl (show s.indices 40+2*k+1<s.indices 42 by omega))]
  have eqOld (j : ℕ) (hj : j<s.indices 0) : oldAt f j=oldAt s j:=by
    simp only [oldAt,readComplex,oldPtr,h.frame _ (Or.inl (show s.indices 95+2*j<s.indices 42 by omega)),
      h.frame _ (Or.inl (show s.indices 95+2*j+1<s.indices 42 by omega))]
  obtain ⟨j,hj,hz,small⟩:=nears.exists_old
  have seed : ∃ j : ℕ, j < f.indices 0 ∧ oldAt f j≠keptAt f ∧ distanceScore (keptAt f) (oldAt f j)<64 := by
    refine ⟨j,by omega,?_,?_⟩ <;> simpa only [eqV,eqOld j hj]
  obtain ⟨w,z,ez,hz',cw,sv⟩:=save_nearest f (by rw [time];exact tpos) seed
  obtain ⟨a,ha,off,near,mem⟩:=sv.closest
  rw [n] at ha
  have near' (i : ℕ) (hi : i<s.indices 0) (ne : oldAt s i≠valueAt s k) :
      ‖valueAt s k-oldAt s a‖≤‖valueAt s k-oldAt s i‖ := by
    have nf : oldAt f i≠keptAt f := by simpa only [eqV,eqOld i hi] using ne
    simpa only [eqV,eqOld a ha,eqOld i hi] using near i (by omega) nf
  have tax:=nears.threshold ha (by simpa only [eqV,eqOld a ha] using off) near'
  rw [eqV,eqOld a ha,rptr,h.ctr,n,time] at mem
  let g:={z with pc:=1,indices:=Function.update z.indices 96 (z.indices 96+1)}
  have ex : execute increment 1 {z with pc:=0}=some g:=by simp [increment,g,execute,step,sv.one]
  have hg : Halted increment g:=rfl
  have both:=execute_sequence gapAndSave increment {f with pc:=0} z g w 1 ez hz' ex
  rw [n] at cw
  refine ⟨_,_,both,halted_sequence _ _ _ hg,by omega,?_,?_,?_,?_,?_⟩
  · have c:=sv.ix 96 (by decide)
    change g.indices 96=_
    simp [g,c,h.ctr]
  · intro j hj
    have diff : j≠96:=by unfold stable at hj;omega
    change g.indices j=_
    simp only [g,Function.update_of_ne diff]
    exact (sv.ix j (by unfold stable at hj;omega)).trans (h.ix j hj)
  · intro j hj;exact (sv.real j hj).trans (h.real j hj)
  · intro i hi
    by_cases new : i=k
    · subst i
      exact ⟨_,tax.1,tax.2,by change z.memory _=_;simp [mem]⟩
    · obtain ⟨tau,lb,ub,ev⟩:=h.values i (by omega)
      exact ⟨tau,lb,ub,by change z.memory _=_;rw [mem,Function.update_of_ne (by omega),ev]⟩
  · intro j hj
    change z.memory j=_
    rw [mem,Function.update_of_ne (by omega)];exact h.frame j (by omega)

theorem radii_run (s : MachineState) (σ : ℕ→ℝ) (ctr : s.indices 96=0)
    (vBefore : s.indices 40+2*s.indices 97≤s.indices 42) (oldBefore : s.indices 95+2*s.indices 0≤s.indices 42)
    (tpos : 0<s.registers 90) (nears : ∀ k : ℕ, k < s.indices 97 → Nearest (valueAt s k) (oldAt s) (s.indices 0) (σ k)) :
    ∃ t f,execute radiiCode t {s with pc:=0}=some f ∧ Halted radiiCode f ∧
      t≤s.indices 97*(22*s.indices 0+29)+1 ∧ Radii s f σ (s.indices 97) := by
  apply NLARootAssemblyCountedScan.bounded 96 97 (s.indices 97) (22*s.indices 0+27) rowCode
    (fun k f=>Radii s f σ k) (left:=s.indices 97) (i:=0)
  · intro k f pc h;exact ⟨h.ctr,h.ix,h.real,h.values,h.frame⟩
  · intro k f h;exact ⟨h.ctr,h.ix 97 (by unfold stable;decide)⟩
  · intro k f hk h;exact radii_round h hk vBefore oldBefore tpos (nears k hk)
  · simp
  · exact ⟨ctr,fun _ _=>rfl,fun _ _=>rfl,by omega,fun _ _=>rfl⟩

end NLARootAssemblyGridRadius
end

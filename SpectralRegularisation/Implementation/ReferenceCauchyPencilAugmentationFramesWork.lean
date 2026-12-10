module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilAugmentationDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilAugmentationFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAReferenceCauchyPencilAugmentationProgram NLAReferenceCauchyPencilAugmentationCalls
open NLAReferenceCauchyPencilAugmentationData

structure Frame (lo hi : ℕ) (s t : MachineState) : Prop where
  memory : ∀x,x < lo ∨ hi ≤ x → t.memory x=s.memory x
  indices : ∀i,49950 ≤ i → t.indices i=s.indices i
  reals : ∀i,32 ≤ i → t.registers i=s.registers i

theorem Frame.refl (lo hi : ℕ) (s : MachineState) : Frame lo hi s s :=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem Frame.widen {lo hi lo' hi' : ℕ} {s t : MachineState}
    (h : Frame lo hi s t) (hl : lo' ≤ lo) (hh : hi ≤ hi') : Frame lo' hi' s t := by
  refine ⟨?_,h.indices,h.reals⟩
  intro x hx
  apply h.memory
  omega

theorem Frame.trans {lo hi : ℕ} {s t u : MachineState}
    (h : Frame lo hi s t) (g : Frame lo hi t u) : Frame lo hi s u := by
  exact ⟨fun x hx=>(g.memory x hx).trans (h.memory x hx),
    fun i hi=>(g.indices i hi).trans (h.indices i hi),
    fun i hi=>(g.reals i hi).trans (h.reals i hi)⟩

theorem Frame.join {a b c : ℕ} {s t u : MachineState}
    (h : Frame a b s t) (g : Frame b c t u) (hab : a ≤ b) (hbc : b ≤ c) :
    Frame a c s u := (h.widen (by omega) hbc).trans (g.widen hab (by omega))

theorem Frame.read_before {lo hi : ℕ} {s t : MachineState} (h : Frame lo hi s t)
    (base count i : ℕ) (hb : base+2*count ≤ lo) (hi : i < count) :
    readComplex t.memory base i=readComplex s.memory base i := by
  apply Complex.ext
  · exact h.memory (base+2*i) (Or.inl (by omega))
  · exact h.memory (base+2*i+1) (Or.inl (by omega))

theorem Frame.read_after {lo hi : ℕ} {s t : MachineState} (h : Frame lo hi s t)
    (base i : ℕ) (hb : hi ≤ base) :
    readComplex t.memory base i=readComplex s.memory base i := by
  apply Complex.ext
  · exact h.memory (base+2*i) (Or.inr (by omega))
  · exact h.memory (base+2*i+1) (Or.inr (by omega))

theorem prepared_frame (radix b next lo hi : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=setupAssignments ∨ xs=kTopAssignments ∨ xs=kBottomAssignments ∨
      xs=leftAssignments ∨ xs=rightAssignments ∨ xs=returnAssignments) :
    Frame lo hi s (prepared radix b next xs s) := by
  exact ⟨fun x _=>congrFun (prepared_memory radix b next xs s) x,
    fun i hi=>setting_high radix b next xs s hx i hi,
    fun i _=>congrFun (prepared_reals radix b next xs s) i⟩

theorem callResult_frame (radix b next lo hi : ℕ) (s : MachineState) :
    Frame lo hi s (callResult radix b next s) :=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem pc_frame (lo hi : ℕ) (s : MachineState) (pc : ℕ) : Frame lo hi s {s with pc:=pc} :=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

end NLAReferenceCauchyPencilAugmentationFrames

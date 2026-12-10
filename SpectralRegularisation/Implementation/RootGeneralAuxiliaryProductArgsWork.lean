module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! A fixed block of eleven ordinary index instructions sets all ten FFT
arguments from persistent address registers. A port is a relative register
number chosen when constructing the algorithm, independent of the input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryProduct
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Ports where
  n : ℕ
  w : ℕ
  cols : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  rhs : ℕ
  out : ℕ
  scratch : ℕ

def argCode (p : Ports) : List Assignment := [
  .literal 30 0,
  .add 0 (128000+p.n) 30,
  .add 1 (128000+p.w) 30,
  .add 2 (128000+p.cols) 30,
  .add 15 (128000+p.a) 30,
  .add 16 (128000+p.b) 30,
  .add 17 (128000+p.u) 30,
  .add 18 (128000+p.v) 30,
  .add 19 (128000+p.rhs) 30,
  .add 20 (128000+p.out) 30,
  .add 21 (128000+p.scratch) 30]

theorem arg_safe (p : Ports) : NLANaturalIndexSSA.Safe (argCode p) := by
  simp [argCode,NLANaturalIndexSSA.Safe,NLANaturalIndexSSA.sources,destination] <;> omega

theorem arg_frame (p : Ports) (s : MachineState) (i : ℕ) (hi : 31 ≤ i) :
    (run (argCode p) s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [argCode,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

def bank (s : MachineState) (slot : ℕ) : ℕ := s.indices (128000+slot)

theorem arg_values (p : Ports) (s : MachineState) :
    Args (bank s p.n) (bank s p.w) (bank s p.cols) (bank s p.a) (bank s p.b) (bank s p.u) (bank s p.v) (bank s p.rhs) (bank s p.out) (bank s p.scratch) (run (argCode p) s) := by
  let f:=(run (argCode p) s).indices
  have eqs:=NLANaturalIndexSSA.run_equations (argCode p) (arg_safe p) s
  have hz : f 30=0 := eqs (.literal 30 0) (by simp [argCode])
  have copy (d k : ℕ) (hm : Assignment.add d (128000+k) 30 ∈ argCode p) :
      f d=bank s k := by
    have h:=eqs (.add d (128000+k) 30) hm
    change f d=f (128000+k)+f 30 at h
    rw [hz,Nat.add_zero] at h
    exact h.trans (arg_frame p s _ (by omega))
  exact ⟨copy 0 p.n (by simp [argCode]),
    copy 1 p.w (by simp [argCode]),
    copy 2 p.cols (by simp [argCode]),
    copy 15 p.a (by simp [argCode]),
    copy 16 p.b (by simp [argCode]),
    copy 17 p.u (by simp [argCode]),
    copy 18 p.v (by simp [argCode]),
    copy 19 p.rhs (by simp [argCode]),
    copy 20 p.out (by simp [argCode]),
    copy 21 p.scratch (by simp [argCode])⟩

end NLARootGeneralAuxiliaryProduct
end

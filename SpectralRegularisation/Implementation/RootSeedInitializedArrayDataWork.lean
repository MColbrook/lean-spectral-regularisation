module

public import SpectralRegularisation.Implementation.RootSeedInitializedValuesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation

structure ArrayData (s f : MachineState) : Prop where
  cache : Cache s f
  saved_bits : f.indices 61010=chosenBits (s.indices 0)
  precision : 2*(1/2:ℝ)^(chosenBits (s.indices 0)) ≤ NLARootSeedProductBudget.seedEpsilon (s.indices 0)
  bit_bound : chosenBits (s.indices 0) ≤ 8+4*s.indices 0
  hmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory
  umatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory=1
  vmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) f.memory=1
  outside : ∀addr,
    (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 18 ∨ s.indices 18+2*(s.indices 0*s.indices 0) ≤ addr) →
    f.memory addr=s.memory addr
  indices : ∀i, 61100 ≤ i → f.indices i=s.indices i
  reals : ∀r, 89 ≤ r → f.registers r=s.registers r

theorem ArrayData.transfer {s f g : MachineState} (h : ArrayData s f)
    (hm : g.memory=f.memory) (hr : g.registers=f.registers) (hi : g.indices=f.indices) :
    ArrayData s g :=by
  constructor
  · exact h.cache.preserved (fun i _ => congrFun hi i)
  · exact (congrFun hi 61010).trans h.saved_bits
  · exact h.precision
  · exact h.bit_bound
  · rw [hm];exact h.hmatrix
  · rw [hm];exact h.umatrix
  · rw [hm];exact h.vmatrix
  · intro addr hH hU hV
    exact (congrFun hm addr).trans (h.outside addr hH hU hV)
  · intro i hi'
    exact (congrFun hi i).trans (h.indices i hi')
  · intro r hr'
    exact (congrFun hr r).trans (h.reals r hr')

theorem array_matrices {s h u v : MachineState} (hL : Layout s)
    (hH : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) h.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory)
    (hu : NLARootSeedKrylovMachine.SpanFrame h u (s.indices 17) (s.indices 0*s.indices 0))
    (hU : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) u.memory=1)
    (uv : NLARootSeedKrylovMachine.SpanFrame u v (s.indices 18) (s.indices 0*s.indices 0))
    (hV : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) v.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) u.memory) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) v.memory=
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory ∧
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) v.memory=1 ∧
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) v.memory=1 :=by
  have hHV : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 18 :=by
    have hh:=hL.hu
    have hu':=hL.uv
    omega
  refine ⟨?_,?_,hV.trans hU⟩
  · exact (span_matrix _ _ _ _ u v uv (Or.inl hHV)).trans
      ((span_matrix _ _ _ _ h u hu (Or.inl hL.hu)).trans hH)
  · exact (span_matrix _ _ _ _ u v uv (Or.inl hL.uv)).trans hU

theorem array_outside {s h u v : MachineState}
    (sh : NLARootSeedKrylovMachine.SpanFrame s h (s.indices 16) (s.indices 0*s.indices 0))
    (hu : NLARootSeedKrylovMachine.SpanFrame h u (s.indices 17) (s.indices 0*s.indices 0))
    (uv : NLARootSeedKrylovMachine.SpanFrame u v (s.indices 18) (s.indices 0*s.indices 0)) :
    ∀addr,
      (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 18 ∨ s.indices 18+2*(s.indices 0*s.indices 0) ≤ addr) →
      v.memory addr=s.memory addr :=by
  intro addr hH hU hV
  exact (uv addr hV).trans ((hu addr hU).trans (sh addr hH))

theorem array_clock_bound (n b tp th ti tv : ℕ)
    (hp : tp ≤ 3*b+14) (hh : th ≤ 12*(n*n)+16)
    (hi : ti ≤ 6*n*n+4*n+32) (hv : tv ≤ 12*(n*n)+16) :
    10+1+tp+1+4+1+th+1+2+1+ti+1+3+1+tv+1 ≤ 30*n*n+4*n+3*b+105 :=by
  calc
    _ ≤ 10+1+(3*b+14)+1+4+1+(12*(n*n)+16)+1+2+1+(6*n*n+4*n+32)+1+3+1+(12*(n*n)+16)+1 :=by omega
    _=_ :=by ring

end NLARootSeedInitializedMachine
end

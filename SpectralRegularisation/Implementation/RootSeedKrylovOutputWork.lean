module

public import SpectralRegularisation.Implementation.RootSeedKrylovLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation

structure Output (initial f : MachineState) : Prop where
  count : f.indices 0=initial.indices 0
  hbase : f.indices 15=initial.indices 15
  kbase : f.indices 16=initial.indices 16
  wbase : f.indices 17=initial.indices 17
  xbase : f.indices 18=initial.indices 18
  ybase : f.indices 19=initial.indices 19
  h_words : ∀i < initial.indices 0*initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 15) i=
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 15) i
  basis_words : ∀row < initial.indices 0, ∀col < initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 16) (row*initial.indices 0+col)=
      NLARootSeedKrylovWordBridge.powerWords (initial.indices 0) (initial.indices 15) initial.memory col row
  final_vector : ∀row < initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 18) row=
      NLARootSeedKrylovWordBridge.powerWords (initial.indices 0) (initial.indices 15) initial.memory
        (initial.indices 0) row
  outside : ∀addr,
    (addr < initial.indices 16 ∨ initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ addr) →
    (addr < initial.indices 17 ∨ initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ addr) →
    (addr < initial.indices 18 ∨ initial.indices 18+2*initial.indices 0 ≤ addr) →
    (addr < initial.indices 19 ∨ initial.indices 19+2*initial.indices 0 ≤ addr) →
    f.memory addr=initial.memory addr
  indices : ∀i, 60100 ≤ i → f.indices i=initial.indices i
  reals : ∀r, 10 ≤ r → f.registers r=initial.registers r

theorem krylov_clock_bound (N tl tt : ℕ) (hl : tl ≤ N*iterationClock N+1)
    (ht : tt ≤ 11*N*N+21*N+29) :
    (6*N+24)+1+tl+1+tt+1 ≤ 200*(N+1)^3 := by
  calc
    _≤(6*N+24)+1+(N*iterationClock N+1)+1+(11*N*N+21*N+29)+1 :=by omega
    _≤200*(N+1)^3 :=by
      let T:=(6*N+24)+1+(N*iterationClock N+1)+1+(11*N*N+21*N+29)+1
      calc
        T≤ T+(182*N*N*N+533*N*N+498*N+143) :=Nat.le_add_right _ _
        _=200*(N+1)^3 :=by dsimp [T,iterationClock];ring

end NLARootSeedKrylovMachine
end

module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairDataWork; original source SHA256
b4b3abeedec1e54205220b5207383f517d32f36916527796095b041ea70c2f06. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairData
open DeterministicSpectralRegularisation NLAFFTClientResolventCofactorPairGeometry

structure Inputs (n r s lambda Q F S queries count B : ℕ) (state : MachineState) : Prop where
  n_eq : state.indices 57100=n
  r_eq : state.indices 57101=r
  s_eq : state.indices 57102=s
  lambda_eq : state.indices 57103=lambda
  Q_eq : state.indices 57104=Q
  F_eq : state.indices 57105=F
  S_eq : state.indices 57106=S
  queries_eq : state.indices 57107=queries
  count_eq : state.indices 57108=count
  B_eq : state.indices 57109=B

structure Cache (n r s lambda Q F S queries count B : ℕ) (state : MachineState) : Prop
    extends Inputs n r s lambda Q F S queries count B state where
  zero_eq : state.indices 57590=0
  adjointEnd_eq : state.indices 57503=adjointEnd n s S B

def inputSlots : List ℕ := [57100,57101,57102,57103,57104,57105,57106,57107,57108,57109]

def cachedSlots : List ℕ := inputSlots++[57503,57590]

theorem inputs_transfer (n r s lambda Q F S queries count B : ℕ) (a b : MachineState)
    (h : Inputs n r s lambda Q F S queries count B a)
    (hi : ∀i,i∈inputSlots → b.indices i=a.indices i) : Inputs n r s lambda Q F S queries count B b := by
  exact ⟨(hi 57100 (by simp [inputSlots])).trans h.n_eq,
    (hi 57101 (by simp [inputSlots])).trans h.r_eq,(hi 57102 (by simp [inputSlots])).trans h.s_eq,
    (hi 57103 (by simp [inputSlots])).trans h.lambda_eq,(hi 57104 (by simp [inputSlots])).trans h.Q_eq,
    (hi 57105 (by simp [inputSlots])).trans h.F_eq,(hi 57106 (by simp [inputSlots])).trans h.S_eq,
    (hi 57107 (by simp [inputSlots])).trans h.queries_eq,(hi 57108 (by simp [inputSlots])).trans h.count_eq,
    (hi 57109 (by simp [inputSlots])).trans h.B_eq⟩

theorem cache_transfer (n r s lambda Q F S queries count B : ℕ) (a b : MachineState)
    (h : Cache n r s lambda Q F S queries count B a)
    (hi : ∀i,i∈cachedSlots → b.indices i=a.indices i) : Cache n r s lambda Q F S queries count B b := by
  refine ⟨inputs_transfer n r s lambda Q F S queries count B a b h.toInputs
    (fun i hh=>hi i (by simp only [cachedSlots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false];exact Or.inl hh)),
    (hi 57590 (by simp [cachedSlots])).trans h.zero_eq,
    (hi 57503 (by simp [cachedSlots])).trans h.adjointEnd_eq⟩

theorem cache_high_transfer (n r s lambda Q F S queries count B : ℕ) (a b : MachineState)
    (h : Cache n r s lambda Q F S queries count B a)
    (hi : ∀i,57100 ≤ i → b.indices i=a.indices i) : Cache n r s lambda Q F S queries count B b := by
  apply cache_transfer n r s lambda Q F S queries count B a b h
  intro i hh
  have hb : ∀i∈cachedSlots,57100 ≤ i := by simp [cachedSlots,inputSlots]
  exact hi i (hb i hh)

end NLAFFTClientResolventCofactorPairData

module

/- Attributed actual stored-vector consumer port of StoredCandidateDataWork; original strict
source SHA256 c0322817d51b74a8dd8b0fbe0de9d54ec694a0b9bc40fbc094ba5dd4949f695d. Actual
Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateData
open DeterministicSpectralRegularisation NLAFFTClientStoredCandidateGeometry

structure Inputs (n r s lambda z Q C L SH X W B : ℕ) (state : MachineState) : Prop where
  n_eq : state.indices 58000=n
  r_eq : state.indices 58001=r
  s_eq : state.indices 58002=s
  lambda_eq : state.indices 58003=lambda
  z_eq : state.indices 58004=z
  Q_eq : state.indices 58005=Q
  C_eq : state.indices 58006=C
  L_eq : state.indices 58007=L
  SH_eq : state.indices 58008=SH
  X_eq : state.indices 58009=X
  W_eq : state.indices 58010=W
  B_eq : state.indices 58011=B

structure Cache (n r s lambda z Q C L SH X W B : ℕ) (state : MachineState) : Prop
    extends Inputs n r s lambda z Q C L SH X W B state where
  zero_eq : state.indices 58490=0
  spanNN_eq : state.indices 58402=2*n*n
  cofactorTranspose_eq : state.indices 58403=cofactorTranspose n r s B
  qTranspose_eq : state.indices 58404=qTranspose n r s B
  xTranspose_eq : state.indices 58405=xTranspose n r s B
  rightProduct_eq : state.indices 58406=rightProduct n r s B
  rightOutput_eq : state.indices 58407=rightOutput n r s B
  leftOutput_eq : state.indices 58408=leftOutput n r s B
  scratchBase_eq : state.indices 58409=scratchBase n r s B

def inputSlots : List ℕ := [58000,58001,58002,58003,58004,58005,58006,58007,58008,58009,58010,58011]

def cachedSlots : List ℕ := inputSlots++[58490,58402,58403,58404,58405,58406,58407,58408,58409]

theorem inputs_transfer (n r s lambda z Q C L SH X W B : ℕ) (a b : MachineState)
    (h : Inputs n r s lambda z Q C L SH X W B a) (hi : ∀i,i∈inputSlots → b.indices i=a.indices i) :
    Inputs n r s lambda z Q C L SH X W B b := by
  exact ⟨(hi 58000 (by simp [inputSlots])).trans h.n_eq,
    (hi 58001 (by simp [inputSlots])).trans h.r_eq,
    (hi 58002 (by simp [inputSlots])).trans h.s_eq,
    (hi 58003 (by simp [inputSlots])).trans h.lambda_eq,
    (hi 58004 (by simp [inputSlots])).trans h.z_eq,
    (hi 58005 (by simp [inputSlots])).trans h.Q_eq,
    (hi 58006 (by simp [inputSlots])).trans h.C_eq,
    (hi 58007 (by simp [inputSlots])).trans h.L_eq,
    (hi 58008 (by simp [inputSlots])).trans h.SH_eq,
    (hi 58009 (by simp [inputSlots])).trans h.X_eq,
    (hi 58010 (by simp [inputSlots])).trans h.W_eq,
    (hi 58011 (by simp [inputSlots])).trans h.B_eq⟩

theorem cache_transfer (n r s lambda z Q C L SH X W B : ℕ) (a b : MachineState)
    (h : Cache n r s lambda z Q C L SH X W B a) (hi : ∀i,i∈cachedSlots → b.indices i=a.indices i) :
    Cache n r s lambda z Q C L SH X W B b := by
  refine ⟨inputs_transfer n r s lambda z Q C L SH X W B a b h.toInputs
    (fun i hh=>hi i (by simp only [cachedSlots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false];exact Or.inl hh)),
    (hi 58490 (by simp [cachedSlots])).trans h.zero_eq,
    (hi 58402 (by simp [cachedSlots])).trans h.spanNN_eq,
    (hi 58403 (by simp [cachedSlots])).trans h.cofactorTranspose_eq,
    (hi 58404 (by simp [cachedSlots])).trans h.qTranspose_eq,
    (hi 58405 (by simp [cachedSlots])).trans h.xTranspose_eq,
    (hi 58406 (by simp [cachedSlots])).trans h.rightProduct_eq,
    (hi 58407 (by simp [cachedSlots])).trans h.rightOutput_eq,
    (hi 58408 (by simp [cachedSlots])).trans h.leftOutput_eq,
    (hi 58409 (by simp [cachedSlots])).trans h.scratchBase_eq⟩

theorem cache_high_transfer (n r s lambda z Q C L SH X W B : ℕ) (a b : MachineState)
    (h : Cache n r s lambda z Q C L SH X W B a) (hi : ∀i,58000 ≤ i → b.indices i=a.indices i) :
    Cache n r s lambda z Q C L SH X W B b := by
  apply cache_transfer n r s lambda z Q C L SH X W B a b h
  intro i hh
  have hb : ∀i∈cachedSlots,58000 ≤ i := by simp [cachedSlots,inputSlots]
  exact hi i (hb i hh)

end NLAFFTClientStoredCandidateData

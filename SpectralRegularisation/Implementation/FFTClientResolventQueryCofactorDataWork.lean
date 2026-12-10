module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorDataWork; original source SHA256
b7add6ff06458ef120cfa467f3e72384211ff2ef1447a403e7266242b67df20c. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorData
open DeterministicSpectralRegularisation

structure Cache (n k p count queries lambda K L R B : ℕ) (s : MachineState) : Prop where
  n_eq : s.indices 56500=n
  k_eq : s.indices 56501=k
  inner_eq : s.indices 56502=p
  count_eq : s.indices 56503=count
  queries_eq : s.indices 56504=queries
  lambda_eq : s.indices 56505=lambda
  K_eq : s.indices 56506=K
  L_eq : s.indices 56507=L
  R_eq : s.indices 56508=R
  B_eq : s.indices 56509=B
  zero_eq : s.indices 56590=0

def cachedSlots : List ℕ := [56500,56501,56502,56503,56504,56505,56506,56507,56508,56509,56590]

theorem cache_transfer (n k p count queries lambda K L R B : ℕ) (s t : MachineState)
    (h : Cache n k p count queries lambda K L R B s)
    (hi : ∀i,i∈cachedSlots → t.indices i=s.indices i) :
    Cache n k p count queries lambda K L R B t := by
  exact ⟨(hi 56500 (by simp [cachedSlots])).trans h.n_eq,
    (hi 56501 (by simp [cachedSlots])).trans h.k_eq,
    (hi 56502 (by simp [cachedSlots])).trans h.inner_eq,
    (hi 56503 (by simp [cachedSlots])).trans h.count_eq,
    (hi 56504 (by simp [cachedSlots])).trans h.queries_eq,
    (hi 56505 (by simp [cachedSlots])).trans h.lambda_eq,
    (hi 56506 (by simp [cachedSlots])).trans h.K_eq,
    (hi 56507 (by simp [cachedSlots])).trans h.L_eq,
    (hi 56508 (by simp [cachedSlots])).trans h.R_eq,
    (hi 56509 (by simp [cachedSlots])).trans h.B_eq,
    (hi 56590 (by simp [cachedSlots])).trans h.zero_eq⟩

theorem cache_high_transfer (n k p count queries lambda K L R B : ℕ) (s t : MachineState)
    (h : Cache n k p count queries lambda K L R B s)
    (hi : ∀i,56500 ≤ i → t.indices i=s.indices i) :
    Cache n k p count queries lambda K L R B t := by
  apply cache_transfer n k p count queries lambda K L R B s t h
  intro i hh
  have hb : ∀i∈cachedSlots,56500 ≤ i := by simp [cachedSlots]
  exact hi i (hb i hh)

theorem cache_at_pc (n k p count queries lambda K L R B pc : ℕ) (s : MachineState)
    (h : Cache n k p count queries lambda K L R B s) :
    Cache n k p count queries lambda K L R B {s with pc:=pc} :=
  cache_high_transfer n k p count queries lambda K L R B s _ h (fun _ _=>rfl)

end NLAFFTClientResolventQueryCofactorData

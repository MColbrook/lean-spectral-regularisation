module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdWholeNodeRunWork

@[expose] public section

/-! Proof-only envelopes for the actually charged local HGCD segments.
The finite maximum is not computed by the machine and is not an input oracle.
Its later asymptotic bound must be derived from the concrete product clock. -/

noncomputable section
namespace NLAPolynomialHalfGcdClockBounds

def productEnvelope (radix P : ℕ) : ℕ :=
  (Finset.range (5*P+1)).sup (NLAToomRootExecution.rootClock radix)

def liftEnvelope (P : ℕ) : ℕ :=
  22*(2*Nat.clog 2 (P+1)+2*Nat.clog 2 (P*P+1)+Nat.clog 2 (3*(P*P)+1))+117

def firstLocal (radix B P : ℕ) : ℕ :=
  4*productEnvelope radix P+68*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+liftEnvelope P+872+80*P+358

def secondLocal (radix B P : ℕ) : ℕ :=
  12*productEnvelope radix P+156*(2*P-1)+342*P+341*Nat.clog 2 (B+1)+liftEnvelope P+1535

def divisionLocal (radix P : ℕ) : ℕ :=
  let L := Nat.clog 2 (P+1)
  L*(2*productEnvelope radix P+192*P+102)+2*productEnvelope radix P+
    452*P+64*P+11*P+72*P+3*L+22*(2*L+Nat.clog 2 (P*P+1))+581

def entryLocal (radix P : ℕ) : ℕ := 8*productEnvelope radix P+1733*P+922

def nodeLocal (radix B P : ℕ) : ℕ :=
  firstLocal radix B P+divisionLocal radix P+entryLocal radix P+secondLocal radix B P

theorem product_le (radix P Q : ℕ) (hQ : Q ≤ 5*P) :
    NLAToomRootExecution.rootClock radix Q ≤ productEnvelope radix P := by
  exact Finset.le_sup (Finset.mem_range.mpr (by omega))

theorem productEnvelope_le (radix P bound : ℕ)
    (h : ∀ Q,Q ≤ 5*P → NLAToomRootExecution.rootClock radix Q ≤ bound) :
    productEnvelope radix P ≤ bound := by
  apply Finset.sup_le
  intro Q hQ
  exact h Q (by have h := Finset.mem_range.mp hQ;omega)

theorem lift_le (P k a c : ℕ) (hk : k ≤ P) (ha : a ≤ P) (hc : c ≤ P) :
    NLAPolynomialResultantLiftFactorMachine.liftClock k a c ≤ liftEnvelope P := by
  have h1 := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2) (Nat.add_le_add_right hk 1)
  have h2 := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2)
    (Nat.add_le_add_right (Nat.mul_le_mul hk hk) 1)
  have h3 : k*(a+c)+k*k+1 ≤ 3*(P*P)+1 := by
    have h := Nat.mul_le_mul hk (Nat.add_le_add ha hc)
    have h' := Nat.mul_le_mul hk hk
    nlinarith only [h,h']
  have h4 := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2) h3
  unfold NLAPolynomialResultantLiftFactorMachine.liftClock liftEnvelope
  omega

theorem first_local_bound (radix B P k a c callTicks returnTicks : ℕ)
    (hk : k ≤ P) (ha : a ≤ P) (hc : c ≤ P) (hCall : callTicks ≤ 80*P+358)
    (hReturn : returnTicks ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+
      341*Nat.clog 2 (B+1)+NLAPolynomialResultantLiftFactorMachine.liftClock k a c+24*(2*P-1)+872) :
    callTicks+returnTicks ≤ firstLocal radix B P := by
  have hp := product_le radix P P (by omega)
  have hl := lift_le P k a c hk ha hc
  unfold firstLocal
  omega

theorem second_local_bound (radix B P k a c ticks : ℕ) (hk : k ≤ P) (ha : a ≤ P) (hc : c ≤ P)
    (hTicks : ticks ≤ 12*NLAToomRootExecution.rootClock radix P+156*(2*P-1)+342*P+
      341*Nat.clog 2 (B+1)+NLAPolynomialResultantLiftFactorMachine.liftClock k a c+1535) :
    ticks ≤ secondLocal radix B P := by
  have hp := product_le radix P P (by omega)
  have hl := lift_le P k a c hk ha hc
  unfold secondLocal
  omega

theorem entry_local_bound (radix P Q N M ticks : ℕ) (hQ : Q ≤ 4*P) (hN : N ≤ P) (hM : M ≤ P)
    (hTicks : ticks ≤ 8*NLAToomRootExecution.rootClock radix (P+Q)+151*(P+Q)+88*(2*(P+Q)-1)+76*P+11*(N+M)+922) :
    ticks ≤ entryLocal radix P := by
  have hp := product_le radix P (P+Q) (by omega)
  unfold entryLocal
  omega

theorem division_local_bound (radix P N c d Q ticks : ℕ)
    (hN : N ≤ P) (hc : c ≤ P) (hd : d ≤ P) (hM : d+1 ≤ P) (hQ : Q ≤ 4*P)
    (hTicks : ticks ≤ Nat.clog 2 (max (d+1) (N-d))*(2*NLAToomRootExecution.rootClock radix Q+48*Q+102)+
      2*NLAToomRootExecution.rootClock radix Q+113*Q+64*N+11*(N-d)+72*(d+1)+
      3*Nat.clog 2 (max (d+1) (N-d))+22*(Nat.clog 2 (c+1)+Nat.clog 2 (d+1)+Nat.clog 2 (c*d+1))+581) :
    ticks ≤ divisionLocal radix P := by
  have hp := product_le radix P Q (by omega)
  have hl := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2)
    (max_le (by omega : d+1 ≤ P+1) (by omega : N-d ≤ P+1))
  have hlc := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2) (Nat.add_le_add_right hc 1)
  have hld := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2) (Nat.add_le_add_right hd 1)
  have hlcd := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2)
    (Nat.add_le_add_right (Nat.mul_le_mul hc hd) 1)
  have hm := Nat.mul_le_mul hl (by omega : 2*NLAToomRootExecution.rootClock radix Q+48*Q+102 ≤
    2*productEnvelope radix P+192*P+102)
  dsimp only [divisionLocal]
  omega

end NLAPolynomialHalfGcdClockBounds
end

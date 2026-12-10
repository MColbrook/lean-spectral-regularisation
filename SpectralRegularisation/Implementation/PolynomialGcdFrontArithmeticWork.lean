module

public import SpectralRegularisation

@[expose] public section

/-! Pure additive frontier arithmetic. These expressions describe no
execution, allocation oracle or input-size derivation by themselves. -/
set_option autoImplicit false
namespace NLAPolynomialGcdFrontArithmetic

def continuationIncrement (N M P CN DN Q : ℕ) : ℕ :=
  2*(N+M)+50000*P^2+1139*P+4*DN+2*CN+278*Q+2+
    14*(N+M+Q)+8*(272*(N+M+Q))+8*(N+M)

theorem continuationIncrement_bound (size N M P CN DN Q : ℕ)
    (hN : N≤size) (hM : M≤size) (hP : P≤size)
    (hCN : CN≤size) (hDN : DN≤size) (hQ : Q≤4*size) :
    continuationIncrement N M P CN DN Q+4400*size≤200000*(size+1)^2 := by
  have hSquare : P^2≤size^2 := Nat.pow_le_pow_left hP 2
  unfold continuationIncrement
  nlinarith [hSquare]

theorem whole_positive_front_bound (arena size N M P CN DN Q : ℕ)
    (hN : N≤size) (hM : M≤size) (hP : P≤size)
    (hCN : CN≤size) (hDN : DN≤size) (hQ : Q≤4*size) :
    arena+2*(N+M)+50000*P^2+1139*P+4*DN+2*CN+278*Q+2+
      14*(N+M+Q)+8*(272*(N+M+Q))+8*(N+M)+4400*size≤
        arena+200000*(size+1)^2 := by
  have h:=continuationIncrement_bound size N M P CN DN Q hN hM hP hCN hDN hQ
  unfold continuationIncrement at h
  omega

theorem whole_probe_front_bound (arena size N M P CN DN Q : ℕ)
    (hN : N≤size) (hM : M≤size) (hP : P≤size)
    (hCN : CN≤size) (hDN : DN≤size) (hQ : Q≤4*size) :
    arena+2*(N+M)+50000*P^2+1139*P+4*DN+2*CN+278*Q+2+
      14*(N+M+Q)+8*(272*(N+M+Q))+8*(N+M)≤
        arena+200000*(size+1)^2 := by
  have h:=whole_positive_front_bound arena size N M P CN DN Q hN hM hP hCN hDN hQ
  omega

theorem whole_two_probe_positive_front_bound (arena size N M P CN DN Q : ℕ)
    (hN : N≤size) (hM : M≤size) (hP : P≤size)
    (hCN : CN≤size) (hDN : DN≤size) (hQ : Q≤4*size) :
    arena+2*(2*(N+M)+50000*P^2+1139*P)+4*DN+2*CN+278*Q+2+
      14*(N+M+Q)+8*(272*(N+M+Q))+8*(N+M)+4400*size≤
        arena+200000*(size+1)^2 := by
  have hSquare : P^2≤size^2 := Nat.pow_le_pow_left hP 2
  nlinarith [hSquare]

theorem whole_probe_base_front_bound (arena size N M P : ℕ)
    (hN : N≤size) (hM : M≤size) (hP : P≤size) :
    arena+2*(N+M)+50000*P^2+1139*P+4400*size≤arena+200000*(size+1)^2 := by
  have hSquare : P^2≤size^2 := Nat.pow_le_pow_left hP 2
  nlinarith [hSquare]

end NLAPolynomialGcdFrontArithmetic

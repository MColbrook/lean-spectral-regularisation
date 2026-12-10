module

public import SpectralRegularisation.Implementation.BrentKungModularPowerProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerClock

/-- Ghost clock for actual controller rounds, not an instruction or input. -/
def loopClock (radix e n : ℕ) : ℕ :=
 if h : n=0 then 6 else
   2*NLABrentKungModularProductProgram.productClock radix e+24*e+3*(n/2)+58+
     loopClock radix e (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def powerClock (radix e n : ℕ) : ℕ := 20*e+40+loopClock radix e n

theorem loopClock_zero (radix e : ℕ) : loopClock radix e 0=6 := by
 rw [loopClock]
 simp

theorem loopClock_step (radix e n : ℕ) (hn : 0<n) :
 loopClock radix e n=
   2*NLABrentKungModularProductProgram.productClock radix e+24*e+3*(n/2)+58+
     loopClock radix e (n/2) := by
 rw [loopClock,dite_eq_right (Nat.ne_of_gt hn)]

theorem binary_clog_step (n : ℕ) (hn : 0<n) :
 Nat.clog 2 (n+1)=Nat.clog 2 (n/2+1)+1 := by
 have h := Nat.clog_of_one_lt (b:=2) (n:=n+1) (by decide) (by omega)
 have hDiv : (n+1+2-1)/2=n/2+1 := by omega
 simpa only [hDiv] using h

/-- Every subtraction-loop quotient is charged; their geometric sum is linear
in the exponent. Only the two modular products are multiplied by bit length. -/
theorem loopClock_bound (radix e n : ℕ) :
 loopClock radix e n≤
   (2*NLABrentKungModularProductProgram.productClock radix e+24*e+58)*Nat.clog 2 (n+1)+3*n+6 := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hZero : n=0
   · subst n
     simp [loopClock_zero]
   · have hn : 0<n := Nat.pos_of_ne_zero hZero
     have hTail := ih (n/2) (Nat.div_lt_self hn (by decide))
     rw [loopClock_step radix e n hn,binary_clog_step n hn]
     simp only [Nat.mul_add,Nat.mul_one]
     omega

theorem powerClock_bound (radix e n : ℕ) :
 powerClock radix e n≤
   (2*NLABrentKungModularProductProgram.productClock radix e+24*e+58)*Nat.clog 2 (n+1)+3*n+20*e+46 := by
 have h := loopClock_bound radix e n
 dsimp [powerClock]
 omega

end NLABrentKungModularPowerClock

module

public import SpectralRegularisation.Implementation.RootTerminalPolynomialBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootIndividualReference NLARootGeneralGenerator NLAExternalUniformMatrixBackend

def polynomialLoopCoefficient (q R : ℕ) (be : UniformBackend) (C : ℝ) : ℕ :=
  2^16*(⌈totalRoundCoefficient q R be C⌉₊+3)+2

theorem fast_loop_clock (q R : ℕ) (be : UniformBackend) (C : ℝ) (p : Parameters) (j : ℕ) :
    (T p-j)*(polynomialBudget q R be C p.n p.L+3)+2 ≤
    polynomialLoopCoefficient q R be C*(p.n+1)^4*p.L^12:=by
  let n:=p.n
  let L:=p.L
  let c:=⌈totalRoundCoefficient q R be C⌉₊
  have lv : 1≤L:=p.level_positive
  have a := one_le_pow₀ (n:=2) (show 1≤n+1 by omega)
  have b := one_le_pow₀ (n:=11) lv
  have ab : 1≤(n+1)^2*L^11:=one_le_mul_of_one_le_of_one_le a b
  have tail : 1≤(n+1)^4*L^12:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by omega)) (one_le_pow₀ lv)
  have cost : polynomialBudget q R be C n L+3≤(c+3)*(n+1)^2*L^11:=by
    change c*(n+1)^2*L^11+3≤_;nlinarith only [ab]
  have roundCount : T p-j≤2^16*(n+1)^2*L:=by
    have sq : n^2≤(n+1)^2:=Nat.pow_le_pow_left (Nat.le_succ n) 2
    have bound:=Nat.mul_le_mul_right L (Nat.mul_le_mul_left (2^16) sq)
    exact (Nat.sub_le _ _).trans bound
  have all:=Nat.mul_le_mul roundCount cost
  change _ ≤ (2^16*(c+3)+2)*(n+1)^4*L^12
  nlinarith only [all,tail]

theorem uniform_terminal_loop {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (trm : ¬accelerated p)
    (j : ℕ) (s : MachineState) (cp : PricedCheckpoint p base j s) (pc : s.pc=0) :
    ∃ (t : ℕ) (f : MachineState),execute (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))) t s=some f ∧
      Halted (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))) f ∧
      CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f) ∧
      t≤polynomialLoopCoefficient q R be C*(p.n+1)^4*p.L^12 := by
  obtain ⟨t,f,run,halt,ok,budget⟩:=fast_terminal_loop sch hq be adopt seed trm
    (polynomial_round_budget q R be C p) j s cp pc
  exact ⟨t,f,run,halt,ok,budget.trans (fast_loop_clock q R be C p j)⟩

#print axioms fast_loop_clock
#print axioms uniform_terminal_loop
end NLARootTerminalClock
end

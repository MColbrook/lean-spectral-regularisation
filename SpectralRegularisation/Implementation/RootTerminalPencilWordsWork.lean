module

public import SpectralRegularisation.Implementation.RootTerminalPencilGeometryWork
public import SpectralRegularisation.Implementation.RootTerminalPhaseKernelWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilGeometryWork

@[expose] public section

/-! Physical p/q words for the terminal branch. The two literal writes
initialize the first-step exponential coefficient of the zero proxy. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalPhase
open DeterministicSpectralRegularisation NLARootLiteralFirstSelection
  NLARootTerminalExecution NLARootLocalStagePotential NLARootFirstIndividualPencil

def zeroProgram : Program := [.literal 20 0 1,.literal 21 0 2,.halt]

def zeroed (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 20 0) 21 0}

theorem zero_executes (s : MachineState) :
    execute zeroProgram 2 {s with pc:=0}=some (zeroed s) ∧ Halted zeroProgram (zeroed s) := by
  constructor
  · simp [zeroProgram,zeroed,execute,step,Function.update]
  · rfl

theorem zero_coefficient (s : MachineState) : NLAExponentialWeightCoefficientProgram.coefficientInput (zeroed s)=0 := by
  apply Complex.ext <;> simp [NLAExponentialWeightCoefficientProgram.coefficientInput,zeroed,Function.update]

theorem computed_pencil {n ticks : ℕ} {A : CMatrix n} {δ : ℝ} {p : Parameters}
    {s f g k : MachineState} {i : Fin n} (r : Reference n A δ p s) (d : Directions n s f i)
    (hc : Conjugated n f g) (hp : PairOutput n f g k ticks) (t : ℂ) :
    (B n f+t • F n f).charpoly=P n f-Polynomial.C t*Q n f := by
  obtain ⟨hP,hP1⟩:=physical_polynomials r d hc
  have he:=(physical_charpoly r d hc t).trans (hp.pencil t)
  change (B n f+t • F n f).charpoly=(inputMatrix n f g).charpoly-Polynomial.C t*
    ((inputMatrix n f g).charpoly-(inputMatrix n f g+inputOuter n f g).charpoly) at he
  rw [hP,hP1] at he
  exact he

theorem computed_inputs {n ticks : ℕ} {A : CMatrix n} {δ : ℝ} {p : Parameters}
    {s f g k : MachineState} {i : Fin n} (hn : 0<n) (r : Reference n A δ p s)
    (d : Directions n s f i) (hrad : f.registers 106180=p.radius)
    (hc : Conjugated n f g) (hp : PairOutput n f g k ticks) :
    Inputs n (P n f) (Q n f) p.radius (zeroed (returned k)) := by
  obtain ⟨h0,_,_,_,_,hP,_,hQ,_,hFront⟩:=returned_values d.dimension hc hp
  obtain ⟨pp,pp1⟩:=physical_polynomials r d hc
  have qq : (inputMatrix n f g).charpoly-(inputMatrix n f g+inputOuter n f g).charpoly=Q n f := by
    rw [pp,pp1]
    rfl
  have layout:=coefficient_layout n (f.indices 31)
  have fr:=current_reference r d
  refine ⟨h0,?_,zero_coefficient _,(p_properties n f).1,fr.simple,(p_properties n f).2,
    q_degree n f hn,?_,?_,?_,?_,?_⟩
  · change (zeroed (returned k)).registers 106180=p.radius
    simpa [zeroed,Function.update] using (returned_reals hc hp 106180 (by decide) (Or.inl (by decide))).trans hrad
  · change (returned k).indices 126150+2*(n+1) ≤ (returned k).indices 31
    rw [hP,hFront]
    exact layout.2.1
  · change (returned k).indices 126152+2*(n+1) ≤ (returned k).indices 31
    rw [hQ,hFront]
    exact layout.2.2.2
  · change (returned k).indices 120004+2*n ≤ (returned k).indices 31
    rw [returned_indices hc hp 120004 (by decide) (Or.inr (by decide)) (Or.inl (by decide))]
    exact fr.nodes_span.trans (returned_growth d.dimension hc hp)
  · intro j hj
    change NLAPolynomialDegree.readComplex (returned k).memory ((returned k).indices 126150) j=_
    rw [hP,returned_memory_eq]
    exact (hp.p j hj).trans (congrArg (fun q : Polynomial ℂ=>q.coeff j) pp)
  · intro j hj
    change NLAPolynomialDegree.readComplex (returned k).memory ((returned k).indices 126152) j=_
    rw [hQ,returned_memory_eq]
    exact (hp.q j hj).trans (congrArg (fun q : Polynomial ℂ=>q.coeff j) qq)

end NLARootTerminalPhase
end

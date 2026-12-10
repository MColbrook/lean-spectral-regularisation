module

public import SpectralRegularisation.Implementation.RootTerminalPencilWordsWork
public import SpectralRegularisation.Implementation.RootTerminalPhysicalGainWork
public import SpectralRegularisation.Implementation.RootTerminalRadiusFrameWork

@[expose] public section

/-! One fixed terminal prefix for the first, zero-proxy stage. It combines
the selected physical direction, both characteristic polynomials, exact
zero weight, padded discriminant selection and publication of the scalar. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
namespace NLARootTerminalPhase
open DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLABalancedRecoveryStageSequence NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator

def sourceProgram (backend : UniformBackend) : Program :=
  sequenceProgram sourceDirections (sequenceProgram NLARootFirstIndividualPencil.program
    (sequenceProgram zeroProgram (NLARootFirstIndividualPhase.program backend)))

def directionClock (n L : ℕ) : ℕ :=
  NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+500*(n+1)^2+178*n+
    16*NLARootFirstIndividualUpdate.basisExponent n L+251

structure Stored (n : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=n
  b : final.indices 120001=initial.indices 120001
  u : final.indices 110014=initial.indices 110014
  v : final.indices 110015=initial.indices 110015
  grows : initial.indices 31≤final.indices 31
  old_memory : ∀ a : ℕ, a < initial.indices 31 → final.memory a=initial.memory a

theorem source_phase (backend : UniformBackend) (p : Parameters) {A : CMatrix p.n} {δ : ℝ}
    {seed : Program} {s : MachineState} (h : Result p.n A δ seed p s) (flag : s.indices 120190=3) :
    ∃ (ticks : ℕ) (f out : MachineState) (i : Fin p.n) (Ab budget : ℕ) (z : ℂ),
      execute (sourceProgram backend) ticks {s with pc:=0}=some out ∧ Halted (sourceProgram backend) out ∧
      (ticks:ℝ) ≤ directionClock p.n p.L+NLARootFirstIndividualPencil.clock p.n+
        NLARootFirstIndividualPhase.clock backend p.n Ab budget+5 ∧
      (1≤Ab ∧ Ab≤2 ∧ budget≤2*Ab) ∧ Directions p.n s f i ∧ Stored p.n f out ∧
      (⟨out.registers 127040,out.registers 127041⟩ : ℂ)=(p.radius:ℂ)*z ∧
      let B:=NLARootFirstIndividualPencil.B p.n f
      let F:=NLARootFirstIndividualPencil.F p.n f
      let y:=phasePoint p ⟨B,0⟩ F F z
      PhaseChoice p ⟨B,0⟩ F F Ab 0 z ∧ (∀ j,¬y.B.charpoly.IsRoot (nodes p.n s j)) ∧
        potential p y≥potential p ⟨B,0⟩+1 := by
  obtain ⟨td,f,i,ed,hd,cd,violate,d⟩:=source_directions h flag
  have ref:=current_reference h.reference d
  have radius : f.registers 106180=p.radius := (radius_word ed).trans h.parameter_radius.symm
  obtain ⟨tp,j,g,k,ep,hp,cp,hc0,hpair0⟩:=NLARootFirstIndividualPencil.actual_execution p.n
    {f with pc:=0} rfl d.dimension ref.nodes_span (d.spans _ (by decide) (by decide))
    (d.spans _ (by decide) (by decide)) (fun q hq=>ref.node_norm ⟨q,hq⟩)
  have hc : NLARootFirstIndividualPencil.Conjugated p.n f g := {hc0 with}
  have hpairs : NLARootFirstIndividualPencil.PairOutput p.n f g k j :=hpair0
  have ready:=computed_inputs (n:=p.n) (by have:=p.order;omega) h.reference d radius hc hpairs
  obtain ⟨tf,tk,front,Ab,budget,ix,ke,z,ef,hf,cf,hkernel⟩:=generic_execution backend p.order ready
  let mid:=NLARootFirstIndividualPencil.returned k
  let last:={NLARootFirstIndividualPhase.returned ke with pc:=NLARootFirstIndividualPhase.size backend}
  have ez:=zero_executes mid
  have e1:=execute_sequence zeroProgram (NLARootFirstIndividualPhase.program backend) {mid with pc:=0}
    (zeroed mid) last 2 tf ez.1 ez.2 ef
  have h1:=halted_sequence zeroProgram (NLARootFirstIndividualPhase.program backend) _ hf
  have e2:=execute_sequence NLARootFirstIndividualPencil.program
    (sequenceProgram zeroProgram (NLARootFirstIndividualPhase.program backend)) {f with pc:=0}
    {mid with pc:=NLARootFirstIndividualPencil.size} _ tp _ ep hp e1
  have h2:=halted_sequence NLARootFirstIndividualPencil.program _ _ h1
  have e3:=execute_sequence sourceDirections
    (sequenceProgram NLARootFirstIndividualPencil.program
      (sequenceProgram zeroProgram (NLARootFirstIndividualPhase.program backend))) {s with pc:=0} f _ td _ ed hd e2
  have h3:=halted_sequence sourceDirections _ _ h2
  have phase:=physical_choice p (computed_pencil h.reference d hc hpairs) hkernel
  have gain:=avoidance_gain p h flag d violate phase
  let out:=NLARootFirstIndividualPhase.returned ke
  have dmid : mid.indices 0=p.n:=(NLARootFirstIndividualPencil.returned_values d.dimension hc hpairs).1
  have pg : f.indices 31≤mid.indices 31:=NLARootFirstIndividualPencil.returned_growth d.dimension hc hpairs
  have lastFront : out.indices 31=mid.indices 31 :=
    NLARootFirstIndividualPhase.returned_metadata hkernel 31 (by decide) (by decide)
  have ptr (idx : ℕ) (lo : 90000 ≤ idx) (a : idx < 116060 ∨ 116093 ≤ idx)
      (b : idx < 126000 ∨ 126200 ≤ idx) (c : idx < 127000 ∨ 127200 ≤ idx) :
      out.indices idx=f.indices idx :=
    (NLARootFirstIndividualPhase.returned_indices hkernel idx lo c).trans
      (NLARootFirstIndividualPencil.returned_indices hc hpairs idx lo a b)
  have stored : Stored p.n f out := by
    refine ⟨(NLARootFirstIndividualPhase.returned_values (initial:=zeroed mid) dmid hkernel).1,ptr _ (by decide)
      (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      ptr _ (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      ptr _ (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),?_,?_⟩
    · rw [lastFront]
      exact pg
    · intro a ha
      exact (NLARootFirstIndividualPhase.returned_memory hkernel a (Or.inl (ha.trans_le pg))).trans
        (NLARootFirstIndividualPencil.returned_memory hc hpairs a (Or.inl ha))
  let final:=relocateState sourceDirections.length (relocateState NLARootFirstIndividualPencil.program.length
    (relocateState zeroProgram.length last))
  have finalStore : Stored p.n f final:=
    ⟨stored.dimension,stored.b,stored.u,stored.v,stored.grows,stored.old_memory⟩
  have published : (⟨final.registers 127040,final.registers 127041⟩ : ℂ)=(p.radius:ℂ)*z := by
    simpa only [final,relocateState,last] using NLARootFirstIndividualPhase.returned_scalar hkernel
  refine ⟨td+1+(tp+1+(2+1+tf)),f,final,i,Ab,budget,z,e3,h3,?_,hkernel.budgets,d,finalStore,
    published,phase,gain⟩
  change ((td+1+(tp+1+(2+1+tf)):ℕ):ℝ)≤_
  push_cast
  have cd' : (td:ℝ)≤directionClock p.n p.L:=by exact_mod_cast cd
  have cp' : (tp:ℝ)≤NLARootFirstIndividualPencil.clock p.n:=by exact_mod_cast cp
  linarith only [cd',cp',cf]

end NLARootTerminalPhase
end

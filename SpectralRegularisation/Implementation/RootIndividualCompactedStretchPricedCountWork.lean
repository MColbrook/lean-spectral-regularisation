module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompactedCountWork
public import SpectralRegularisation.Implementation.RootIndividualCompactedBodyUniformClockWork
public import SpectralRegularisation.Implementation.RootIndividualLoopPricedCountWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootRecurrentSelector
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

/-- The counter of the executed compacted loop is controlled by the actual
potential increase, giving the sharper O(n L) number of individual updates. -/
theorem compacted_stretch_priced_count {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (acc : accelerated p) (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (ticks k : ℕ) (f : MachineState),
      execute (compactedIndividualStretch sch be) ticks {b with pc:=0}=some f ∧
      Halted (compactedIndividualStretch sch be) f ∧
      IndividualCheckpoint p A base k f ∧ Layout p.n f ∧ f.indices 114016≠1 ∧
      j≤k ∧ k-j<200*p.n*p.L ∧
      stateEnergy p b+((k-j:ℕ):ℝ)*(p.n:ℝ)/100≤stateEnergy p f ∧
      (ticks:ℝ)≤((3000027*(p.n+1)^2*p.L+300*(p.n+1)^2+2:ℕ):ℝ)+
        ((k-j:ℕ):ℝ)*(compactedBodyCoefficient q R be C*((p.n:ℝ)+1)^2*(p.L:ℝ)^11+4)+3 := by
  have pcEnergy (a : MachineState) (pc : ℕ) : stateEnergy p {a with pc:=pc}=stateEnergy p a:=by
    unfold stateEnergy
    rfl
  have registerEnergy (a : MachineState) (pc v : ℕ) :
      stateEnergy p {a with pc:=pc,indices:=Function.update a.indices 6 v}=stateEnergy p a:=by
    unfold stateEnergy
    rfl
  obtain ⟨u,a,ea,ha,ca,cu⟩:=create_priced_checkpoint h ctl
  have aEnergy:=lookahead_preserves_energy h ctl ea ha
  obtain ⟨c,s,es,hs,cc,layout,cp,_,sEnergy⟩:=compact_individual_checkpoint ca
  have init:=execute_sequence _ _ _ _ _ _ _ ea ha es
  have ih:=halted_sequence roundLookahead compact s hs
  let first:=relocateState roundLookahead.length s
  have startCP : IndividualCheckpoint p A base j {first with pc:=0}:=by
    simpa only [Function.update_eq_self,first,relocateState] using checkpoint_registers cp 0 (s.indices 6)
  have firstEnergy : stateEnergy p {first with pc:=0}=stateEnergy p b:=by
    simpa only [first,relocateState,pcEnergy] using sEnergy.trans aEnergy
  let I (k : ℕ) (s : MachineState):=IndividualCheckpoint p A base k s ∧ Layout p.n s ∧ j≤k ∧
    stateEnergy p b+((k-j:ℕ):ℝ)*(p.n:ℝ)/100≤stateEnergy p s
  let P:=compactedIndividualBody sch be
  let U:=compactedBodyCoefficient q R be C*((p.n:ℝ)+1)^2*(p.L:ℝ)^11
  let Done (k : ℕ) (s : MachineState):=k<T p ∧ I k s ∧ s.indices 114016≠1
  have cap (k : ℕ) (s : MachineState) (inv : I k s) : k<T p:=
    terminal_ledger_length inv.1.stored.seed inv.1.stored.ledger
  have stop (k : ℕ) (s : MachineState) (inv : I k s) (flag : s.indices 114016≠1) :
      Done k (NLARootIndividualLoop.exitState P s) := by
    obtain ⟨checkpoint,layout,lower,energy⟩:=inv
    refine ⟨cap k s ⟨checkpoint,layout,lower,energy⟩,
      ⟨checkpoint_registers checkpoint (4+P.length) 1,compact_layout_registers layout (4+P.length) 1,lower,?_⟩,?_⟩
    · simpa only [NLARootIndividualLoop.exitState,NLARootIndividualLoop.ready,registerEnergy] using energy
    · simpa [NLARootIndividualLoop.exitState,NLARootIndividualLoop.ready] using flag
  have advance (k : ℕ) (s : MachineState) (inv : I k s) (one : s.indices 114016=1) :
      ∃ (t : ℕ) (f : MachineState),execute P t (NLARootIndividualLoop.ready s)=some f ∧
        Halted P f ∧ I (k+1) (NLARootIndividualLoop.ready f) ∧ (t:ℝ)≤U := by
    obtain ⟨checkpoint,layout,lower,energy⟩:=inv
    obtain ⟨t,f,ex,hx,cp,lay,ct⟩:=compacted_body_uniform_clock sch hq be adopt acc checkpoint layout one
    have gain:=compacted_individual_body_gain sch hq be adopt acc checkpoint one ex hx
    refine ⟨t,f,ex,hx,?_,by simpa only [U,mul_assoc] using ct⟩
    refine ⟨cp,compact_layout_registers lay 0 1,by omega,?_⟩
    have next : k+1-j=k-j+1:=by omega
    rw [next]
    push_cast
    simp only [NLARootIndividualLoop.ready,registerEnergy]
    nlinarith only [energy,gain]
  have initial : I j {first with pc:=0}:=by
    refine ⟨startCP,{layout with},le_rfl,?_⟩
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_div,add_zero,firstEnergy]
    exact le_rfl
  have small:=cap j _ initial
  obtain ⟨t,f,k,ex,hx,done,_,clock⟩:=NLARootIndividualLoop.finite_execution_priced P (T p) U I Done cap stop advance
    (T p-j) j {first with pc:=0} (by omega) rfl initial
  obtain ⟨_,inv,flag⟩:=done
  obtain ⟨final,lay,lower,energy⟩:=inv
  have next:=checkpoint_registers final (prepareCompactedIndividual.length+f.pc) (f.indices 6)
  simp only [Function.update_eq_self] at next
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n f).charpoly_monic final.stored.ledger.simple
  have upper:=potential_upper p base ⟨physicalB p.n f,physicalE p.n f⟩ h.seed.discriminant nz final.stored.ledger.norm
  have old:=h.ledger.gain
  have npos : 0<(p.n:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) p.order)
  have count : k-j<200*p.n*p.L:=by
    by_contra! bad
    have realBad : 200*(p.n:ℝ)*(p.L:ℝ)≤((k-j:ℕ):ℝ):=by exact_mod_cast bad
    have large:=mul_le_mul_of_nonneg_right realBad npos.le
    unfold stateEnergy at energy
    nlinarith only [upper,old,energy,large,Nat.cast_nonneg j (α:=ℝ)]
  refine ⟨u+1+c+1+t,k,relocateState prepareCompactedIndividual.length f,
    execute_sequence _ _ _ _ _ _ _ init ih ex,halted_sequence _ _ _ hx,
    next,{lay with},flag,lower,count,?_,?_⟩
  · simpa only [relocateState,pcEnergy] using energy
  · have cCap : c≤300*(p.n+1)^2:=by
      dsimp only [compactEnd,squareWords,vectorWords] at cc
      nlinarith only [cc,Nat.zero_le p.n]
    have prefixBound : u+1+c+1≤3000027*(p.n+1)^2*p.L+300*(p.n+1)^2+2:=by omega
    have prefixR : ((u+1+c+1:ℕ):ℝ)≤((3000027*(p.n+1)^2*p.L+300*(p.n+1)^2+2:ℕ):ℝ):=by exact_mod_cast prefixBound
    have joined : ((u+1+c+1+t:ℕ):ℝ)≤((3000027*(p.n+1)^2*p.L+300*(p.n+1)^2+2:ℕ):ℝ)+
        ((k-j:ℕ):ℝ)*(U+4)+3:=by
      push_cast at prefixR ⊢
      linarith only [prefixR,clock]
    simpa only [U,mul_assoc] using joined

end NLARootIndividualReference
end

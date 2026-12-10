module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork
public import SpectralRegularisation.Implementation.RootLiteralInitialReferenceWork

@[expose] public section

/-! Branch 2 of the literal selector and the exact seed data it leaves
available to the batch starter. The selector appends work memory; the
old matrices and eigenvalues are transported using its prefix theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootOldPoleSeedFacts
open scoped Matrix.Norms.L2Operator

theorem selector_branch {n : ℕ} {A : CMatrix n} {delta : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (sel : NLARootLiteralFirstSelection.Result n A delta seed p s) :
    s.indices 120190=2 ↔ 1048576≤n ∧ paperM n 0<NLAIndividualReferenceSelector.badCount s ∧
      NLAIndividualReferenceSelector.totalWeight s<n := by
  rw [sel.flag,←sel.m_value]
  split_ifs <;> simp_all

theorem prefix_seed_facts {n : ℕ} {a b : MachineState} {A X Y : CMatrix n}
    (h : SeedFacts n a A X Y) (mem : ∀ i,i<a.indices 31 → b.memory i=a.memory i)
    (grow : a.indices 31≤b.indices 31)
    (ix : ∀ i : ℕ,i∈[0,91010,91081,91086,91088,91089] → b.indices i=a.indices i)
    (rv : b.registers 90000=a.registers 90000) : SeedFacts n b A X Y := by
  have matP (k : ℕ) (hk : b.indices k=a.indices k) (sp : a.indices k+2*(n*n)≤a.indices 31) :
      mat n b k=mat n a k := by
    unfold mat
    rw [hk]
    exact NLASeedEigenvectorDirectMeaning.matrix_prefix n _ _ _ _ sp mem
  have nodesP : nodes n b=nodes n a := by
    funext i
    unfold nodes
    rw [ix 91081 (by decide)]
    apply Complex.ext
    · exact mem _ (by have:=i.isLt;have:=h.nodes_span;omega)
    · exact mem _ (by have:=i.isLt;have:=h.nodes_span;omega)
  have bp:=matP _ (ix 91086 (by decide)) h.b_span
  have xp:=matP _ (ix 91088 (by decide)) h.x_span
  have yp:=matP _ (ix 91089 (by decide)) h.y_span
  have Hp : paperH n b=paperH n a:=by unfold paperH;rw [ix 91010 (by decide)]
  refine ⟨h.order,(ix 0 (by decide)).trans h.dimension,?_,?_,?_,?_,h.input_norm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rv];exact h.delta_positive
  · rw [rv];exact h.delta_half
  · rw [ix 91010 (by decide)];exact h.level_positive
  · rw [ix 91010 (by decide),rv];exact h.cover
  · rw [ix 91086 (by decide)];exact h.b_span.trans grow
  · rw [ix 91088 (by decide)];exact h.x_span.trans grow
  · rw [ix 91089 (by decide)];exact h.y_span.trans grow
  · rw [ix 91081 (by decide)];exact h.nodes_span.trans grow
  · rw [bp,rv];exact h.error
  · rw [xp,yp];exact h.inverse
  · rw [bp,xp,yp,nodesP];exact h.diagonalization
  · rw [rv,nodesP];exact h.node_gap
  · rw [nodesP];exact h.node_norm
  · rw [rv];exact h.raw_condition
  · rw [xp];exact h.right_bound
  · rw [yp];exact h.dual_bound
  · rw [xp,yp,Hp];exact h.individual

theorem selected_seed_facts {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : Parameters} {s : MachineState} (hA : ‖A‖≤1)
    (sel : NLARootLiteralFirstSelection.Result n A delta seedProgram p s) :
    ∃ X Y : CMatrix n,SeedFacts n s A X Y := by
  obtain ⟨_,_,hist⟩:=sel.history
  rcases hist with ⟨seed,normal,phase,radius,threshold,stats,sinit,ss,
    a,tp,tr,ts,tq,td,_,_,_,cert,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mem,_,_,_,_,_,_,front,indices,reals,_⟩
  have hn : 2≤n:=sel.parameter_n ▸ p.order
  have hd : 0<delta:=sel.parameter_delta ▸ p.delta_positive
  have hu : delta<1/2:=sel.parameter_delta ▸ p.delta_half
  have src:=NLARootLiteralInitialFacts.literal_seed_facts n A delta seed normal cert hn hd hu hA
  refine ⟨_,_,prefix_seed_facts src mem (by omega) ?_ (reals 90000 (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sel.reference.dimension.trans src.dimension.symm
  all_goals apply indices <;> decide

end NLARootBatch
end

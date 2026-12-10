module

public import SpectralRegularisation.Implementation.RootBatchSelectorSeedWork
public import SpectralRegularisation.Implementation.RootBatchDispatchWork
public import SpectralRegularisation.Implementation.RootBatchStarterGeometryWork
public import SpectralRegularisation.Implementation.RootLiteralInitialReferenceWork

@[expose] public section

/-! The literal flag-2 call executes the old-pole starter at the already
computed radius. It returns a stored one-column representation, disjoint
reference nodes, true simple roots and root-call geometry. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootOldPoleSeedFacts
  NLAResolventTrueVectors NLARootInitialReferenceController NLARootOldPoleOneColumn
  NLARootOldPoleInitialRuntime NLARootOldPoleInitialRuntimeRoot NLARootOldPoleInitialRuntimeProgram
open scoped Matrix.Norms.L2Operator

def starterProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) := batchGate (initialRuntimeProgram sch)

theorem starter_called {n q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {A : CMatrix n} {delta : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (sel : NLARootLiteralFirstSelection.Result n A delta seed p s) (hA : ‖A‖≤1) (flag : s.indices 120190=2) :
    ∃ (t : ℕ) (f : MachineState) (D : SourceData n 1 1),
      execute (starterProgram sch) (4+t) {s with pc:=0}=some f ∧ Halted (starterProgram sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2 ∧
      NLARootOldPoleInitialRuntime.Result q R (gateState s 0) f ∧
      NLALocalIterationRootGeometry.Geometry f ∧ SourceWords n f D ∧ D.H=H p ∧
      ‖D.B-A‖<delta/3 ∧ 8*NLARootOldPoleReferenceDistance.paperG0 n delta≤‖D.B.charpoly.discr‖ ∧
      (∀ i,i<s.indices 31 → f.memory i=s.memory i) ∧ f.indices 0=n ∧ f.indices 1=1 ∧
      f.registers 106120=min p.radius (eta p) ∧ Function.Injective D.eigenvals ∧
      ∃ g,execute (initialRuntimeProgram sch) t (gateState s 0)=some g ∧
        Halted (initialRuntimeProgram sch) g ∧ f=relocateState 4 g := by
  let b:=gateState s 0
  obtain ⟨X,Y,sf⟩:=selected_seed_facts hA sel
  have bF : SeedFacts n b A X Y:=sf.transfer rfl (by
    intro i hi
    apply gate_index <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hi <;> omega) rfl
  have bM : b.indices 107700=paperM p.n p.depth:=by
    rw [sel.parameter_n,sel.parameter_depth]
    exact (gate_index s 0 107700 (by decide) (by decide)).trans sel.m_value
  have bL : b.indices 91010=p.L:=(gate_index s 0 91010 (by decide) (by decide)).trans sel.parameter_L.symm
  have bD : b.registers 90000=p.delta:=sel.saved_delta.trans sel.parameter_delta.symm
  have bR : b.registers 106180=p.radius:=sel.parameter_radius.symm
  have bN : b.indices 0=p.n:=bF.dimension.trans sel.parameter_n.symm
  have bMpos : 1≤b.indices 107700:=bM ▸ (paperM_bounds p).1
  have hr : 0<b.registers 106180:=bR ▸ p.radius_positive
  have hr1 : b.registers 106180≤1:=by rw [bR];linarith [radius_small p,p.delta_half]
  have next : b.registers 90000^2*(b.indices 107700:ℝ)/((2:ℝ)^40*(b.indices 0:ℝ)^2*(b.indices 91010:ℝ)) <
      (2*b.registers 106180)^2 := by rw [bD,bR,bM,bL,bN];exact p.radius_next
  obtain ⟨t,raw,ex,hh,ct,ib⟩:=initialRuntimeProgram_correct sch hq b rfl (bF.dimension ▸ bF.order)
    bF.level_positive bF.delta_positive hr (bF.dimension ▸ bF.x_span) (bF.dimension ▸ bF.y_span)
    (bF.dimension ▸ bF.b_span) (bF.dimension ▸ bF.nodes_span)
  obtain ⟨D,hB,hX,hW,hNodes,hQ,hS,hF,hH,_,_,err,disc⟩:=starter_source_data A X Y bF bMpos hr hr1 next ib
  have geometry:=starter_geometry A X Y bF bMpos hr hr1 next ib
  have srF : D.F=NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix 1 (raw.indices 16) raw.memory:=by
    rw [hF]
    ext i j
    have hi : i.val=0:=by omega
    have hj : j.val=0:=by omega
    change (raw.registers 106165:ℂ)=NLAPolynomialDegree.readComplex raw.memory (raw.indices 16) (i.val*1+j.val)
    simpa only [hi,hj,zero_mul,zero_add] using ib.core_words.symm
  have nodeOld : D.eigenvals=nodes n b:=by
    rw [hNodes]
    funext i
    have hi : i.val<b.indices 0:=by rw [bF.dimension];exact i.isLt
    exact NLARootOldPoleInitialRuntimeOutputViews.node_words ib
      (by simpa only [bF.dimension] using bF.nodes_span) ⟨i.val,hi⟩
  have rawL:=ib.high_indices 91010 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hhraw : D.H=paperH n raw:=by rw [hH];unfold paperH;rw [rawL]
  have hhpar : D.H=H p:=by rw [hH];unfold paperH H;rw [bL,sel.parameter_n]
  have rawD := ib.reals 90000 (by decide) (by decide)
  have gap (i j : Fin n) (hij : i≠j) :
      raw.registers 90000/(8*(n:ℝ))≤‖D.eigenvals i-D.eigenvals j‖:=by
    rw [nodeOld,rawD];exact bF.node_gap i j hij
  have oldInj : Function.Injective D.eigenvals:=by
    intro i j eq
    by_contra ne
    have bound:=gap i j ne
    rw [eq,sub_self,norm_zero,rawD] at bound
    have npos : (0:ℝ)<n:=by exact_mod_cast (show 0<n by have:=bF.order;omega)
    exact (not_lt_of_ge bound) (div_pos bF.delta_positive (by positivity))
  have oldRadius : raw.registers 106120=min p.radius (eta p):=by
    rw [ib.radius,ib.eta,bR,bD,bN,bL];rfl
  obtain ⟨exg,hg⟩:=batch_gate_exec flag ex hh
  refine ⟨t,relocateState 4 raw,D,exg,hg,?_,result_pc_transfer ib _,{geometry with},
    ⟨hB,hX,hW,hNodes,hQ,hS,srF,hF,hhraw,gap⟩,hhpar,?_,?_,?_,ib.dimension.trans bF.dimension,
    ib.width,oldRadius,oldInj,raw,ex,hh,rfl⟩
  · simpa only [bF.dimension] using ct
  · simpa only [bD,sel.parameter_delta] using err
  · simpa only [bD,sel.parameter_delta] using disc
  · intro i hi
    exact ib.memory i (Or.inl hi)

end NLARootBatch
end

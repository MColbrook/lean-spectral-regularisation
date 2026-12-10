module

public import SpectralRegularisation.Implementation.RootFirstIndividualGainWindowWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateSpectraWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialIndividualGainWork

@[expose] public section

/-! Transport the actual initial selector weights to the coordinate-adjusted
directions. The old and new snapshots describe the same reference basis. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualGain
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLADegreeOneStationaryCount NLAIndividualReferenceSelector NLAIndividualMatrixVector
open scoped Matrix.Norms.L2Operator BigOperators

theorem direction_window {n ticks : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters}
    {a b : MachineState} (h : NLARootFirstIndividualCall.Result n A δ seed p a b ticks)
    (i : Fin n) (hi : 0<weight b i) :
    (2:ℝ)^weight b i ≤ p.radius*‖basisProjector (matrix n b 120002) (matrix n b 120003) i‖/
        ((2:ℝ)^16*(n:ℝ)*NLASpectralBounds.nearestGap (nodes n b) i) := by
  have dim:=h.first_selection.reference.dimension
  have eqw:=h.meanings.weight i (dim ▸ i.isLt)
  have wx:=h.high_indices 120002 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have ww:=h.high_indices 120003 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have wl:=h.high_indices 120004 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have x:=matrix_prefix n 120002 a b wx h.first_selection.reference.x_span h.memory_prefix
  have w:=matrix_prefix n 120003 a b ww h.first_selection.reference.w_span h.memory_prefix
  have l : nodes n b=nodes n a := by
    funext j
    unfold nodes
    rw [wl]
    apply Complex.ext
    · exact h.memory_prefix _ (by have:=j.isLt;have:=h.first_selection.reference.nodes_span;omega)
    · exact h.memory_prefix _ (by have:=j.isLt;have:=h.first_selection.reference.nodes_span;omega)
  rw [eqw,x,w,l]
  exact dyadic_window h.first_selection i (eqw ▸ hi)

def dirPencil {n : ℕ} {A : CMatrix n} {δ : ℝ} {p : Parameters} {s : MachineState}
    (ref : Reference n A δ p s) : SimpleMatrixPencil n where
  B:=matrix n s 120001
  X:=matrix n s 120002
  W:=matrix n s 120003
  eigenvals:=nodes n s
  hXW:=ref.inverse.1
  hWX:=ref.inverse.2
  hB:=ref.diagonalization
  hSimple:=ref.injective
  u:=readVector n s.memory (s.indices 110014)
  v:=fun i=>star (readVector n s.memory (s.indices 110015) i)

theorem phase_directions {backend : NLAExternalUniformMatrixBackend.UniformBackend}
    {n ticks arena Ab A j : ℕ} {A0 : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z) :
    NLARootFirstIndividualPencil.B n initial=NLARootFirstIndividualPencil.B n directions ∧
      NLARootFirstIndividualPencil.F n initial=NLARootFirstIndividualPencil.F n directions := by
  let e:=h.prior.prior
  have b:=matrix_prefix n 120001 directions pencilInput (e.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
    e.direction.reference.b_span (fun i hi=>e.memory i (Or.inl hi))
  refine ⟨(NLARootFirstIndividualPhase.current_matrix h.prior).trans b,?_⟩
  rw [NLARootFirstIndividualPhase.current_direction h.prior]
  unfold NLARootFirstIndividualPencil.F
  rw [(e.direction_words 110014 (by decide)).2,(e.direction_words 110015 (by decide)).2]

theorem retained_phase_gain {backend : NLAExternalUniformMatrixBackend.UniformBackend}
    {n ticks arena Ab A j : ℕ} {A0 : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z) :
    let x:=NLARootFirstIndividualPhase.point p initial
    let F:=NLARootFirstIndividualPencil.F p.n initial
    potential p x+(∑ i : Fin n,(weight directions i:ℝ))/100 ≤ potential p (phasePoint p x F F z) := by
  have hn:=h.prior.parameters.1
  subst n
  let sel:=h.prior.prior.direction
  let D:=dirPencil sel.reference
  let u0:=readVector p.n directions.memory (directions.indices 110010)
  let v0:=readVector p.n directions.memory (directions.indices 110011)
  let gamma:=fun i:Fin p.n=>weight directions i
  obtain ⟨large,_,mass,k,cert,_⟩:=NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ sel h.prior.prior.called
  have act : accelerated p := ⟨by rw [sel.first_selection.parameter_depth];decide,large⟩
  have mass' : p.n≤∑ i,gamma i := mass.trans_eq (sum_weights directions _ sel.reference.dimension)
  have dirs:=phase_directions h
  have paperF : NLARootFirstIndividualPencil.F p.n initial=outerProduct D.u D.v :=
    dirs.2.trans (NLARootFirstIndividualUpdate.adjusted_outer _ _)
  have paperX : NLARootFirstIndividualPhase.point p initial=⟨D.B,0⟩ := by
    exact congrArg (fun b=>(⟨b,0⟩:Point p.n)) dirs.1
  have phase:=NLARootFirstIndividualUpdate.adjusted_phase h
  rw [paperF,paperX] at phase
  have cert' : NLAIndividualAllocatedDirectionsMath.Certificate p.n D.X D.W
      (fun i=>(gamma i:ℝ)) u0 v0 D.u (fun i=>star (D.v i)) k := by
    simpa only [D,dirPencil,gamma,u0,v0,star_star] using cert
  have corr : frob (0:CMatrix p.n)≤eta p := by
    simpa [frob,frobeniusSquared] using (eta_positive p).le
  have gain:=individual_gain p act D 0 gamma u0 v0 k Ab 0 z 0 cert' mass'
    (fun i hi=>direction_window sel i hi) phase corr (by
      unfold corrected
      simp only [add_zero]
      have nn:=norm_nonneg (phasePoint p ⟨D.B,0⟩ (outerProduct D.u D.v) (outerProduct D.u D.v) z).B.charpoly.discr
      linarith)
  dsimp only
  rw [paperX,paperF]
  exact gain.1

end NLARootFirstIndividualGain
end

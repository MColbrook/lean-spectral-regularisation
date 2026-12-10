module

public import SpectralRegularisation.Implementation.RootBatchRecurrentCommittedHeaderWork
public import SpectralRegularisation.Implementation.RootBatchBudgetedOrdinaryGrowingSourceWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadTableMoveWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLARootGeneralCandidate
  NLAFFTClientResolventStoredSourceData NLARootBatch.ExactHead NLAGeneralRectangularProductWords NLARootLocalStagePotential NLARootBatch.Log
open NLAFFTClientCauchyDenseCanonicalData NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem rectangular_words_on_segment {n m b:ℕ}{a c:ℕ→ℝ}
    (h:∀x,b≤x → x<b+2*(n*m) → c x=a x): rawMatrix c b n m=rawMatrix a b n m:=by
  ext i j : 1
  have limited:=left_end b n m i.val j.val i.isLt j.isLt
  simp only [Nat.mul_assoc] at limited
  change NLAPolynomialDegree.readComplex c b (i.val*m+j.val)=NLAPolynomialDegree.readComplex a b (i.val*m+j.val)
  apply pair_preserved <;> apply h <;> omega
theorem LoggedReference.from_log_prefix {p:Parameters}{k bank low:ℕ}{X W:CMatrix p.n}{v:Fin p.n→ℂ}{a f:MachineState}
    (h:LoggedReference p k bank X W v a)(before:BasesBeforeLog p.n bank a)(finish:recordBase p.n bank (k+1)≤low)
    (up:a.indices 31≤f.indices 31)(old:∀x,x<low → f.memory x=a.memory x)
    (regs:∀i∈growingReferencePorts,f.indices i=a.indices i):LoggedReference p k bank X W v f:=by
  have bx:bank≤low:=by unfold recordBase at finish;omega
  have h2:LoggedReference p k bank X W v f:=by
    have px:=regs 120002 (by decide)
    have pw:=regs 120003 (by decide)
    have pn:=regs 131141 (by decide)
    refine ⟨(regs _ (by decide)).trans h.dim,(regs _ (by decide)).trans h.n0,(regs _ (by decide)).trans h.count,
      (regs _ (by decide)).trans h.records,(regs _ (by decide)).trans h.precision,h.logLive.trans up,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [pn];exact h.nodeLive.trans up
    · rw [regs 130803 (by decide)];exact h.xLive.trans up
    · rw [regs 130804 (by decide)];exact h.yLive.trans up
    · rw [px];exact h.XLive.trans up
    · rw [pw];exact h.WLive.trans up
    · rw [px];exact (square_before before.right (fun i hi=>old i (hi.trans_le bx))).trans h.xview
    · rw [pw];exact (square_before before.left (fun i hi=>old i (hi.trans_le bx))).trans h.wview
    · rw [pn];exact (nodes_before before.nodes (fun i hi=>old i (hi.trans_le bx))).trans h.nodes
    · rw [regs 120004 (by decide),pn];exact h.original
  exact h2
theorem OrdinaryGrowingSource.after_group_refresh {p:Parameters}{k bank F low r l:ℕ}{D:SourceData p.n r l}{a f:MachineState}
    (before:OrdinaryGrowingSource D k bank a)(base:BasesBeforeLog p.n bank a)
    (finish:recordBase p.n bank (k+1)≤low)(up:a.indices 31≤f.indices 31)(prior:∀x,x<low → f.memory x=a.memory x)
    (regs:∀i∈growingReferencePorts,f.indices i=a.indices i)(num:NumeratorInputs D F f)(bound:F≤f.indices 31)
    (port:f.indices 187610=a.indices 187610)
    (core:∀x,a.indices 187610≤x → x<a.indices 187610+2*(r*l) → f.memory x=a.memory x):
    OrdinaryGrowingSource D k bank f:=by
  have h:=before.ref.from_log_prefix base finish up prior regs
  have mat:D.B=logMatrix D.X₀ D.W₀ D.eigenvals k bank f.memory:=by
    rw [log_matrix_before D.X₀ D.W₀ D.eigenvals finish prior];exact before.mat
  refine ⟨h,⟨num.right_rank,num.left_rank⟩,⟨?_,num.q,?_,num.left,h.xview,h.wview⟩,?_,mat⟩
  · rw [h.original];exact h.nodes
  · rw [port];exact (rectangular_words_on_segment core).trans before.stored.f
  · refine ⟨?_,num.right_span.trans bound,?_,num.left_span.trans bound,?_,h.XLive,h.WLive⟩
    · rw [h.original];exact h.nodeLive
    · rw [port];exact before.live.f.trans up
    · have:=h.nodeLive;omega
end NLARootBatch.Log.Pack
end

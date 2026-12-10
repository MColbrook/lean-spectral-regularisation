module

public import SpectralRegularisation.Implementation.RootRepeatedPhysicalCoordinateInputsWork
public import SpectralRegularisation.Implementation.RootWeightedPhaseUpdateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLARootRecurrentPhase NLAMatrixMemoryRefinement
  NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator

structure PriorWords {n : ℕ} (ref : SimpleMatrixPencil n) (row : Fin n→ℂ) (s : MachineState) : Prop where
  nodes : readVector n s.memory (s.indices 120004)=ref.eigenvals
  x : readMatrix s.memory (s.indices 120002) n=ref.X
  w : readMatrix s.memory (s.indices 120003) n=ref.W
  left : readVector n s.memory (s.indices 110012)=ref.W.mulVec ref.u
  right : readVector n s.memory (s.indices 110013)=vecMul row ref.X
  ls : s.indices 120004+2*n≤s.indices 31
  xs : s.indices 120002+2*(n*n)≤s.indices 31
  ws : s.indices 120003+2*(n*n)≤s.indices 31
  us : s.indices 110012+2*n≤s.indices 31
  vs : s.indices 110013+2*n≤s.indices 31

theorem transport_prior_words {n : ℕ} {ref : SimpleMatrixPencil n} {row : Fin n→ℂ} {s f : MachineState}
    (p : PriorWords ref row s) (grow : s.indices 31≤f.indices 31)
    (ix : ∀ i, i∈[120004,120002,120003,110012,110013] → f.indices i=s.indices i)
    (mem : ∀ i, i < s.indices 31 → f.memory i=s.memory i) : PriorWords ref row f :=by
  obtain ⟨nodes,x,w,left,right,ls,xs,ws,us,vs⟩:=p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ix 120004 (by decide),NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ ls mem,nodes]
  · rw [ix 120002 (by decide),NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ xs mem,x]
  · rw [ix 120003 (by decide),NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ ws mem,w]
  · rw [ix 110012 (by decide),NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ us mem,left]
  · rw [ix 110013 (by decide),NLAIndividualAllocatedDirectionsState.vector_prefix n _ _ _ _ vs mem,right]
  · rw [ix 120004 (by decide)];exact ls.trans grow
  · rw [ix 120002 (by decide)];exact xs.trans grow
  · rw [ix 120003 (by decide)];exact ws.trans grow
  · rw [ix 110012 (by decide)];exact us.trans grow
  · rw [ix 110013 (by decide)];exact vs.trans grow

theorem direction_prior_words {p : Parameters} {A : CMatrix p.n} {dir b r f g : MachineState}
    {z : ℂ} {k : ℕ} (h : SelectedAgain p A dir z b r f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    PriorWords (fittedPencil h g) (readVector p.n g.memory (g.indices 110015)) g :=by
  have n0:=(frame.ports 0 (by decide)).trans h.installed.1.dimension
  have live:=frame_spans frame h.installed.2.1
  obtain ⟨_,nl,_,_,vals,_,_⟩:=NLARootRecurrentDirection.retained_views n0 live res
  obtain ⟨us,vs,lw,rw0,_⟩:=recurrent_direction_coordinates h frame res wt
  have views:=read_after_selector frame h.installed.2.1
  obtain ⟨_,_,_,dim,fr,mem⟩:=NLARootRecurrentDirection.ports f
  have a:=res.output_spans 110014 (by decide)
  rw [fr] at a
  have grow:f.indices 31≤g.indices 31:=by omega
  have lowMem (i : ℕ) (hi : i < f.indices 31) : g.memory i=f.memory i:=
    (res.persistent.memory i (Or.inl (fr ▸ hi))).trans (congrFun mem i)
  have xp : g.indices 120002=f.indices 120002:=res.persistent.high _ (by decide) (Or.inr (by decide))
  have wp : g.indices 120003=f.indices 120003:=res.persistent.high _ (by decide) (Or.inr (by decide))
  have xs : f.indices 120002+2*(p.n*p.n)≤f.indices 31:=by simpa only [Nat.mul_assoc] using live.right
  have ws : f.indices 120003+2*(p.n*p.n)≤f.indices 31:=by simpa only [Nat.mul_assoc] using live.inverse
  refine ⟨vals.trans views.2.2.2.2,?_,?_,lw,rw0,nl,xp ▸ xs.trans grow,wp ▸ ws.trans grow,us,vs⟩
  · rw [xp,NLAIndividualAllocatedDirectionsState.matrix_prefix p.n _ _ _ _ xs lowMem,NLARootInstalledArrayViews.matrix_words]
    exact views.2.2.1
  · rw [wp,NLAIndividualAllocatedDirectionsState.matrix_prefix p.n _ _ _ _ ws lowMem,NLARootInstalledArrayViews.matrix_words]
    exact views.2.2.2.1
end NLARootIndividualReference
end

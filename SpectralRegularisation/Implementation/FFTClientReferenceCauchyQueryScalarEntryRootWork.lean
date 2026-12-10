module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryRootWork; original source SHA256
8c81296846f186bf60c59dff7bf060cdf73b591712dc6d2c1771a926a22defe3. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

def clock (radix n r : ℕ) : ℕ:=NLAFFTClientScalarCauchyQueryRoot.clock radix n r+40*n+66*(r)+185

structure RootOutput (radix n k r row column lambda left right B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  halted : Halted (scalarEntryProgram radix) final
  geometry : Geometry n k r row column lambda left right B final
  values : ∀ j,j<r →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex initial.memory lambda)
        (fun i=>readComplex initial.memory left (row*n+i)) (fun i=>readComplex initial.memory right (i*k+column))
        (readComplex initial.memory (initial.indices 44001) j)
  denominators : ∀ j,j<r →
    readComplex final.memory (NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (readComplex initial.memory (initial.indices 44001) j)
  frontier : final.indices 17=NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)
  denominatorPointer : final.indices 42319=NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)
  memory : ∀ x,x<B ∨ NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)≤x → final.memory x=initial.memory x
  stableFrame : ∀ x,x<gatherLeft n k r B → (∀ j,j<samples r →
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j ∧
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j+1) → final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤clock radix n r

theorem scalarEntryProgram_correct (radix n k r row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=0)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k) (hR : initial.indices 44000=r)
    (hRowArg : initial.indices 43602=row) (hColumnArg : initial.indices 43603=column)
    (hLambdaArg : initial.indices 43604=lambda) (hLeftArg : initial.indices 43605=left)
    (hRightArg : initial.indices 43606=right) (hBArg : initial.indices 43607=B)
    (hRow : row<k) (hColumn : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hQueryBefore : initial.indices 44001+2*r≤B)
    (hAway : ∀ j<r,∀ i<n,readComplex initial.memory (initial.indices 44001) j≠readComplex initial.memory lambda i) :
    ∃ ticks final,RootOutput radix n k r row column lambda left right B ticks initial final := by
  let ready:=prepared radix 0 1 setupAssignments initial
  have hReady : execute (scalarEntryProgram radix) 22 initial=some ready :=
    setup_execution radix 0 1 setupAssignments (by decide) rfl initial (by simpa [address] using hp)
  have hReadyMemory : ready.memory=initial.memory:=prepared_memory radix 0 1 setupAssignments initial
  have hReadyReals : ready.registers=initial.registers:=prepared_reals radix 0 1 setupAssignments initial
  have hGeometry : Geometry n k r row column lambda left right B ready := by
    apply geometry_transfer n k r row column lambda left right B
      (run setupAssignments {initial with pc:=0}) ready
      (setup_values n k r row column lambda left right B {initial with pc:=0}
        hN hK hRowArg hColumnArg hLambdaArg hLeftArg hRightArg hBArg hR)
    intro i _
    exact prepared_index radix 0 1 setupAssignments initial i
  obtain ⟨tl,a,ha⟩:=left_correct radix n k r row column lambda left right B ready rfl hGeometry hRow hLeft
  obtain ⟨tr,b,hb⟩:=right_correct radix n k r row column lambda left right B a ha.pc ha.geometry hColumn hRight
  have hGL : B≤gatherLeft n k r B := by have hh:=gather_after_shift_gap n k r B;omega
  have hGR : gatherLeft n k r B≤gatherRight n k r B := by unfold gatherRight;omega
  have hScratch : gatherRight n k r B≤scratch n k r B := by unfold scratch;omega
  have hLeftPrefix : ∀ x,x<gatherLeft n k r B → a.memory x=initial.memory x := by
    intro x hx;exact (ha.memory x (Or.inl hx)).trans (congrFun hReadyMemory x)
  have hBothPrefix : ∀ x,x<gatherLeft n k r B → b.memory x=initial.memory x := by
    intro x hx;exact (hb.memory x (Or.inl (by omega))).trans (hLeftPrefix x hx)
  have hPoints : ∀ i,i<n → readComplex b.memory lambda i=readComplex initial.memory lambda i := by
    intro i hi
    apply complex_low_frame initial.memory b.memory lambda i (gatherLeft n k r B) hBothPrefix
    omega
  have hReadyQuery : ready.indices 44001=initial.indices 44001 :=
    prepared_high radix 0 1 setupAssignments initial 44001 (by simp [setupAssignments,destination])
  have hQueryIndex : b.indices 44001=initial.indices 44001 :=
    (hb.indices 44001 (by decide)).trans ((ha.indices 44001 (by decide)).trans hReadyQuery)
  have hQueryWords : ∀ j<r,readComplex b.memory (initial.indices 44001) j=
      readComplex initial.memory (initial.indices 44001) j := by
    intro j hj
    apply complex_low_frame initial.memory b.memory (initial.indices 44001) j (gatherLeft n k r B) hBothPrefix
    omega
  have hA : ∀ i,i<n → readComplex b.memory (gatherLeft n k r B) i=readComplex initial.memory left (row*n+i) := by
    intro i hi
    have hh : readComplex b.memory (gatherLeft n k r B) i=readComplex a.memory (gatherLeft n k r B) i := by
      apply complex_low_frame a.memory b.memory (gatherLeft n k r B) i (gatherRight n k r B)
        (fun x hx=>hb.memory x (Or.inl hx))
      unfold gatherRight;omega
    exact hh.trans ((ha.words i hi).trans (congrArg (fun memory=>readComplex memory left (row*n+i)) hReadyMemory))
  have hC : ∀ i,i<n → readComplex b.memory (gatherRight n k r B) i=readComplex initial.memory right (i*k+column) := by
    intro i hi
    apply (hb.words i hi).trans
    apply complex_low_frame initial.memory a.memory right (i*k+column) (gatherLeft n k r B) hLeftPrefix
    exact (right_index_end n k r column i right B hi hColumn hRight).trans hGL
  obtain ⟨te,c,hc⟩:=evaluation_correct radix n k r row column lambda left right B hRadix b hb.pc hb.geometry
    hLambda (by rw [hQueryIndex];exact hQueryBefore) (by
      intro j hj i hi;rw [hQueryIndex,hQueryWords j hj,hPoints i hi];exact hAway j hj i hi)
  obtain ⟨tt,d,hd⟩:=roundtrip_correct radix n k r row column lambda left right B
    (NLAFFTClientScalarCauchyQueryData.outputBase radix n r (scratch n k r B)) c hc.pc hc.geometry hRow hColumn hc.output hc.lower
  have hEnd : scratch n k r B+2*(r)≤NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B) :=
    dead_buffer_in_old_scalar_frame radix n r (scratch n k r B) hc.lower
  have hLeftEnd := (gather_sources_before_scratch n k r B).1
  have hRightEnd := (gather_sources_before_scratch n k r B).2
  have hRootMemory : ∀ x,x<B ∨ NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)≤x → d.memory x=initial.memory x := by
    intro x hx
    have heq:=hd.memory x (by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (by simpa only [samples] using hEnd.trans hx))
    have ceq:=hc.memory x (by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr hx)
    have beq:=hb.memory x (by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · right;omega)
    have aeq:=ha.memory x (by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · right;omega)
    exact heq.trans (ceq.trans (beq.trans (aeq.trans (congrFun hReadyMemory x))))
  refine ⟨22+(tl+(tr+(te+tt))),d,?_,hd.halted,hd.geometry,?_,?_,hd.frontier.trans hc.endAddress,
    hd.denominator.trans hc.denominator,hRootMemory,?_,?_,?_,by
      have htl:=ha.clock;have htr:=hb.clock;have hte:=hc.clock;have htt:=hd.clock
      unfold clock;unfold samples at htt;omega⟩
  · rw [execute_add,hReady,Option.bind_some,execute_add,ha.execution,Option.bind_some,
      execute_add,hb.execution,Option.bind_some,execute_add,hc.execution,Option.bind_some]
    exact hd.execution
  · intro j hj
    rw [hd.words j hj,hc.values j hj,hQueryIndex,hQueryWords j hj]
    exact cauchySum_congr n _ _ _ _ _ _ _ hPoints hA hC
  · intro j hj
    have heq:=complex_high_frame c.memory d.memory
      (NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)) j
      (scratch n k r B+2*(r)) (fun x hx=>hd.memory x (Or.inr hx))
      (denominator_above_dead_buffer radix n r (scratch n k r B))
    rw [heq,hc.denominators j hj,hQueryIndex,hQueryWords j hj,pointProduct_congr n _ _ hPoints]
  · intro x hx hs
    exact (hd.sparseFrame x hs (Or.inl (by omega))).trans
      ((hc.memory x (Or.inl (by omega))).trans (hBothPrefix x hx))
  · intro i hi
    apply (hd.indices i hi).trans ((hc.indices i hi).trans ((hb.indices i hi).trans ((ha.indices i hi).trans ?_)))
    exact prepared_high radix 0 1 setupAssignments initial i (by
      intro a ha;have hh : ∀ a∈setupAssignments,destination a<43700:=by simp [setupAssignments,destination]
      have hha:=hh a ha;omega)
  · intro i hi
    exact (hd.reals i hi).trans ((hc.reals i hi).trans ((hb.reals i hi).trans ((ha.reals i hi).trans (congrFun hReadyReals i))))

end NLAFFTClientReferenceCauchyQueryScalarEntry

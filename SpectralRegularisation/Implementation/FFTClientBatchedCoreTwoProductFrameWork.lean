module

/- Attributed source port of BatchedCoreTwoProductFrameWork; original pinned source SHA256 917057c97e851017bdaa87d6148f305ef82a24edc41d07878a6bb47e5e3625a9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductWindowGeometryWork

@[expose] public section

/-! Exact component interval frame for the SAME finite code. The returned
bufferEnd is distinct from the computed shared matrix scratch upper bound. -/
noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductFrame
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductArguments
open NLAFFTClientBatchedCoreTwoProductWindowCall NLAFFTClientBatchedCoreTwoProductMultiplyCall
open NLAFFTClientBatchedCoreTwoProductJoinCall NLAFFTClientBatchedCoreTwoProductGeometry
open NLABatchedCoreTwoProductWindowReference NLAFFTClientBatchedCoreTwoProductExecution
variable {q R : ℕ}

def scratchEnd (K q R : ℕ) (L : Layout) : ℕ :=
  max (NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (firstLayout L))
    (NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (secondLayout L))

def MemoryFrame (K q R : ℕ) (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ z, (z<L.buffer ∨ bufferEnd L ≤ z) →
    (z<L.output ∨ NLABatchedPolynomialJoinData.outputEnd (joinLayout L) ≤ z) →
    (z<L.arena ∨ scratchEnd K q R L ≤ z) → memory z=initial z

theorem whole_execution_frame (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (twoProductProgram K scheme) ticks s=some t ∧ Halted (twoProductProgram K scheme) t ∧
      t.pc=address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧
      t.indices 17=bufferEnd L ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have bo:=buffer_order L
  have hbW : L.buffer ≤ weightBase L := bo.1
  have hbV : L.buffer ≤ leftBase L := hbW.trans bo.2.1
  have hbR : L.buffer ≤ rightBase L := hbV.trans bo.2.2.1
  have hb1 : L.buffer ≤ firstBase L := hbR.trans bo.2.2.2.1
  have hb2 : L.buffer ≤ secondBase L := hb1.trans bo.2.2.2.2.1
  have hbEnd : L.buffer ≤ bufferEnd L := hb2.trans bo.2.2.2.2.2
  have hbOut : L.buffer ≤ L.output := hbEnd.trans v.buffers_before
  have hbArena : L.buffer ≤ L.arena := by
    have ho:=v.first_arena.output
    change firstBase L+_ ≤ L.arena at ho
    omega
  have hWB : (weightLayout L).source+2*((weightLayout L).sourceRows*(weightLayout L).rowStride+
      (weightLayout L).sourceCols*(weightLayout L).colStride+(weightLayout L).sourceCount) ≤ (weightLayout L).output :=
    v.weights_read.trans hbW
  have hVB : (leftLayout L).source+2*((leftLayout L).sourceRows*(leftLayout L).rowStride+
      (leftLayout L).sourceCols*(leftLayout L).colStride+(leftLayout L).sourceCount) ≤ (leftLayout L).output :=
    v.left_read.trans hbV
  have hRB : (rightLayout L).source+2*((rightLayout L).sourceRows*(rightLayout L).rowStride+
      (rightLayout L).sourceCols*(rightLayout L).colStride+(rightLayout L).sourceCount) ≤ (rightLayout L).output :=
    v.right_read.trans hbR
  obtain ⟨a,ea,pa,ra,ma,xa,ia⟩:=NLAFFTClientBatchedCoreTwoProductPrelude.prelude_execute K scheme L s hpc hi v.precision_pos
  obtain ⟨tw,b,ew,pw,rw,cw,uw,mw,iw,xw⟩:=window_call K scheme L (weightLayout L)
    weightAssignments 7 8 9 (by decide) (by decide) rfl rfl
    (by simp [weightAssignments,destination]) (weight_ready L) hWB (window_shift_bounds L).1 a pa ra
  obtain ⟨tv,c,ev,pv,rv,cv,uv,mv,iv,xv⟩:=window_call K scheme L (leftLayout L)
    leftAssignments 9 10 11 (by decide) (by decide) rfl rfl
    (by simp [leftAssignments,destination]) (left_ready L) hVB (window_shift_bounds L).2.1 b pw rw
  obtain ⟨tr,d,er,pr,rr,cr,ur,mr,ir,xr⟩:=window_call K scheme L (rightLayout L)
    rightAssignments 11 12 13 (by decide) (by decide) rfl rfl
    (by simp [rightAssignments,destination]) (right_ready L) hRB (window_shift_bounds L).2.2 c pv rv
  obtain ⟨t1,e,e1,p1,r1,c1,u1,m1,i1,x1⟩:=multiply_call K scheme hK hq L (firstLayout L)
    firstAssignments 13 14 15 (by decide) (by decide) rfl rfl
    (by simp [firstAssignments,destination]) (first_ready L) v.order_pos
    (column_bounds L v.channels_le v.beta_le).1 (truncation_bounds L).1
    v.first_arena.left v.first_arena.right v.first_arena.output
    (first_sources_before L).1 (first_sources_before L).2 d pr rr
  obtain ⟨t2,f,e2,p2,r2,c2,u2,m2,i2,x2⟩:=multiply_call K scheme hK hq L (secondLayout L)
    secondAssignments 15 16 17 (by decide) (by decide) rfl rfl
    (by simp [secondAssignments,destination]) (second_ready L) v.order_pos
    (column_bounds L v.channels_le v.beta_le).2 (truncation_bounds L).2
    v.second_arena.left v.second_arena.right v.second_arena.output
    (second_sources_before L).1 (second_sources_before L).2 e p1 r1
  obtain ⟨tj,g,ej,pj,rj,cj,uj,mj,ij,xj⟩:=join_call K scheme L f p2 r2 v.buffers_before
  obtain ⟨t,et,ht,pt,rt,out,mt,xt,it⟩:=return_execute K scheme L g pj rj
  have he : execute (twoProductProgram K scheme) (3*chunks L+74+tw+tv+tr+t1+t2+tj+2) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
      ea,Option.bind_some,ew,Option.bind_some,ev,Option.bind_some,er,Option.bind_some,
      e1,Option.bind_some,e2,Option.bind_some,ej,Option.bind_some]
    exact et
  have hc : 3*chunks L+74+tw+tv+tr+t1+t2+tj+2 ≤ executionClock K q R L := by
    simp only [weightAssignments,leftAssignments,rightAssignments,firstAssignments,secondAssignments,
      List.length_cons,List.length_nil] at cw cv cr c1 c2
    dsimp only [executionClock]
    omega
  have wEnd : (weightLayout L).output+2*(weightLayout L).outCount*((weightLayout L).outRows*(weightLayout L).outCols) ≤ bufferEnd L := by
    rw [NLAFFTClientBatchedCoreTwoProductWindowGeometry.weight_end L]
    exact bo.2.2.1.trans (bo.2.2.2.1.trans (bo.2.2.2.2.1.trans bo.2.2.2.2.2))
  have vEnd : (leftLayout L).output+2*(leftLayout L).outCount*((leftLayout L).outRows*(leftLayout L).outCols) ≤ bufferEnd L := by
    rw [NLAFFTClientBatchedCoreTwoProductWindowGeometry.left_end L]
    exact bo.2.2.2.1.trans (bo.2.2.2.2.1.trans bo.2.2.2.2.2)
  have rEnd : (rightLayout L).output+2*(rightLayout L).outCount*((rightLayout L).outRows*(rightLayout L).outCols) ≤ bufferEnd L :=
    (NLAFFTClientBatchedCoreTwoProductWindowGeometry.right_end L).trans (bo.2.2.2.2.1.trans bo.2.2.2.2.2)
  have firstEnd : NLAFFTClientPolynomialTallSkinnyData.outputEnd (firstLayout L) ≤ bufferEnd L := by
    have hh : NLAFFTClientPolynomialTallSkinnyData.outputEnd (firstLayout L) ≤ secondBase L := by
      simpa only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
        NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride,Nat.mul_assoc]
        using (output_capacities L).1
    exact hh.trans bo.2.2.2.2.2
  have secondEnd : NLAFFTClientPolynomialTallSkinnyData.outputEnd (secondLayout L) ≤ bufferEnd L := by
    simpa only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
      NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride,Nat.mul_assoc]
      using (output_capacities L).2
  refine ⟨_,t,he,ht,pt,rt,hc,out,?_,?_,?_⟩
  · intro z hzB hzO hzA
    have outside (lo upper : ℕ) (hlo : L.buffer ≤ lo) (hu : upper ≤ bufferEnd L) : z<lo ∨ upper ≤ z :=
      hzB.elim (fun hz => Or.inl (lt_of_lt_of_le hz hlo)) (fun hz => Or.inr (hu.trans hz))
    have arena1 : z<(firstLayout L).arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (firstLayout L) ≤ z :=
      hzA.elim (fun hz => Or.inl hz) (fun hz => Or.inr ((Nat.le_max_left _ _).trans hz))
    have arena2 : z<(secondLayout L).arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (secondLayout L) ≤ z :=
      hzA.elim (fun hz => Or.inl hz) (fun hz => Or.inr ((Nat.le_max_right _ _).trans hz))
    exact (congrFun mt z).trans ((mj z hzO).trans
      ((m2 z (outside _ _ hb2 secondEnd) arena2).trans
      ((m1 z (outside _ _ hb1 firstEnd) arena1).trans
      ((mr z (outside _ _ hbR rEnd)).trans
      ((mv z (outside _ _ hbV vEnd)).trans
      ((mw z (outside _ _ hbW wEnd)).trans (congrFun ma z)))))))
  · intro i hi'
    exact (it i hi').trans ((ij i hi').trans ((i2 i hi').trans ((i1 i hi').trans
      ((ir i hi').trans ((iv i hi').trans ((iw i hi').trans (ia i hi')))))))
  · intro i hi'
    exact (congrFun xt i).trans ((xj i hi').trans ((x2 i hi').trans ((x1 i hi').trans
      ((xr i hi').trans ((xv i hi').trans ((xw i hi').trans (congrFun xa i)))))))

end NLAFFTClientBatchedCoreTwoProductFrame

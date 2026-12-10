module

/- Attributed source port of BatchedCoreTwoProductExecutionWork; original pinned source SHA256 af5fe57cae214ab838a82fdc728ce0e0bf9385a2a8cc9970343925f0ba2bdcd9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductPreludeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductGeometryWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductMultiplyCallWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductJoinCallWork
public import SpectralRegularisation.Implementation.BatchedCoreTwoProductWindowReferenceWork

@[expose] public section

/-! Whole finite execution, prefix protection and charged clock for the actual
lower/leaf code. Identification with the lower/leaf polynomial operator is a
separate semantic refinement; there is no prepared polynomial/trace/budget input. -/
noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductArguments
open NLAFFTClientBatchedCoreTwoProductWindowCall NLAFFTClientBatchedCoreTwoProductMultiplyCall
open NLAFFTClientBatchedCoreTwoProductJoinCall NLAFFTClientBatchedCoreTwoProductGeometry
open NLABatchedCoreTwoProductWindowReference
variable {q R : ℕ}

structure MatrixArena (V : NLAFFTClientPolynomialTallSkinnyData.Layout) : Prop where
  left : V.left+2*(V.rows*NLAFFTClientPolynomialTallSkinnyData.leftStride V+V.inner*V.inputCount+V.inputCount) ≤ V.arena
  right : V.right+2*(V.inner*NLAFFTClientPolynomialTallSkinnyData.rightStride V+V.cols*V.inputCount+V.inputCount) ≤ V.arena
  output : V.output+2*(V.rows*(V.cols*V.keep)+V.cols*V.keep+V.keep) ≤ V.arena

structure Valid (L : Layout) : Prop where
  order_pos : 0<L.order
  channels_le : L.channels ≤ L.order
  beta_le : L.beta ≤ L.order
  precision_pos : 0<L.halfPrecision
  weights_read : sourceReadEnd (weightLayout L) ≤ L.buffer
  left_read : sourceReadEnd (leftLayout L) ≤ L.buffer
  right_read : sourceReadEnd (rightLayout L) ≤ L.buffer
  first_arena : MatrixArena (firstLayout L)
  second_arena : MatrixArena (secondLayout L)
  buffers_before : bufferEnd L ≤ L.output

def executionClock (K q R : ℕ) (L : Layout) : ℕ :=
  3*chunks L+158+windowClock (weightLayout L)+windowClock (leftLayout L)+windowClock (rightLayout L)+
    NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout L)+
    NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (secondLayout L)+
    NLABatchedPolynomialJoinExecution.joinClock (joinLayout L)

theorem whole_execution (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hpc : s.pc=0)
    (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (twoProductProgram K scheme) ticks s=some t ∧ Halted (twoProductProgram K scheme) t ∧
      t.pc=address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧
      t.indices 17=bufferEnd L ∧ (∀ z, z<L.buffer → t.memory z=s.memory z) ∧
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
  refine ⟨_,t,he,ht,pt,rt,hc,out,?_,?_,?_⟩
  · intro z hz
    have zw : z<(weightLayout L).output := lt_of_lt_of_le hz hbW
    have zv : z<(leftLayout L).output := lt_of_lt_of_le hz hbV
    have zr : z<(rightLayout L).output := lt_of_lt_of_le hz hbR
    have z1 : z<(firstLayout L).output := lt_of_lt_of_le hz hb1
    have z2 : z<(secondLayout L).output := lt_of_lt_of_le hz hb2
    have za : z<L.arena := lt_of_lt_of_le hz hbArena
    exact (congrFun mt z).trans ((mj z (Or.inl (lt_of_lt_of_le hz hbOut))).trans
      ((m2 z (Or.inl z2) (Or.inl za)).trans ((m1 z (Or.inl z1) (Or.inl za)).trans
      ((mr z (Or.inl zr)).trans ((mv z (Or.inl zv)).trans ((mw z (Or.inl zw)).trans (congrFun ma z)))))))
  · intro i hi'
    exact (it i hi').trans ((ij i hi').trans ((i2 i hi').trans ((i1 i hi').trans
      ((ir i hi').trans ((iv i hi').trans ((iw i hi').trans (ia i hi')))))))
  · intro i hi'
    exact (congrFun xt i).trans ((xj i hi').trans ((x2 i hi').trans ((x1 i hi').trans
      ((xr i hi').trans ((xv i hi').trans ((xw i hi').trans (congrFun xa i)))))))

end NLAFFTClientBatchedCoreTwoProductExecution

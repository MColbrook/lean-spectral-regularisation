module

public import SpectralRegularisation.Implementation.RootAssemblyObservedReturnedChildWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentGapWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentParameterFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyParentOrderedPlacementWork
public import SpectralRegularisation.Implementation.RootAssemblyChildDimensionWordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyRetainedCollection
  NLARootAssemblyChildCrop NLARootAssemblyStoredChild NLARootAssemblyChildReceiver
open scoped Matrix.Norms.L2Operator BigOperators Classical

def roundPacket:=sequenceProgram core moveProgram

/-- The four parent-layout port invariants and every word of the next actual
recursive input follow from an arbitrary halted corrected rescan. The child
uses H/2 and delta/64. The adjacent parent matrices survive the copy. -/
theorem current_recursive_packet {p:Parameters} {A base:CMatrix p.n} {j scanTime:ℕ} {before r s:MachineState}
    (h:RoundObservation p A base j before r s) (ctl:RoundControls p before)
    (scan:execute secondSelector scanTime {before with pc:=0}=some s) (halt:Halted secondSelector s)
    (acc:accelerated p) (flag:s.indices 114016=0) (bad:0<s.indices 114013):
    ∃ (t : ℕ) (o parent : MachineState) (m : ℕ),
      execute roundPacket t {s with pc:=0}=some o ∧ Halted roundPacket o ∧ t≤2250*(p.n+1)^3 ∧
      m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.depth=0 → (p.n-m)^1000≤p.n^947) ∧ (p.depth=1 → (p.n-m)^50≤p.n^39) ∧
      o.indices 150083=p.n-m ∧ ParentData p.n m s parent ∧ OrderedPlacement p.n parent o ∧ parent.registers 90000=p.delta ∧ Receiver p.n m parent o ∧
      ‖childMatrix p.n m parent‖≤1 ∧ 0<p.delta/64 ∧ p.delta/64<1/2 ∧
      let S:=readMatrix o.memory (parent.indices 91063) p.n
      let J:=readMatrix o.memory (parent.indices 91064) p.n
      let T:=readMatrix o.memory (parent.indices 91065) p.n
      T=J*matrix p.n s 120001*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧
      (∀ a b : Fin p.n,m ≤ a.val → b.val<m → T a b=0) :=by
  have hd:0<p.delta:=p.delta_positive
  have hh:p.delta<1/2:=p.delta_half
  have saved:s.registers 90000=p.delta:=(rescan_parameter_words ctl scan).1
  obtain ⟨_,_,_,_,_,_,_,_,simple,_⟩:=current_retained_reference h acc flag
  have inj:Function.Injective (nodes p.n s):=simple
  have gaps:=rescan_gap_words h scan halt
  obtain ⟨u,a,m,e,ea,ha,cu,dim,count,tol,sp,jp,tp,front,md,pos,small,first,second,cm,mono,cutoff,theory⟩:=current_returned_child h acc flag bad
  have fits : a.indices 91065+2*(p.n*p.n)≤a.indices 31 := by rw [tp,front];omega
  obtain ⟨v,b,eb,hb,cv,br⟩:=move p.n m a (by omega) dim (count.trans md.symm) fits
  have ex:=execute_sequence core moveProgram {s with pc:=0} a b u v ea ha eb
  have keep (z : ℕ) (hz : z+2*(p.n*p.n)≤a.indices 31) :
      readMatrix b.memory z p.n=readMatrix a.memory z p.n := by
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq p.n z (packet p.n (a.indices 31))
    · unfold packet;omega
    · intro j hj;exact br.frame j (Or.inl hj)
  have ks:=keep (a.indices 91063) (by rw [sp,front];omega)
  have kj:=keep (a.indices 91064) (by rw [jp,front];omega)
  have kt:=keep (a.indices 91065) fits
  obtain ⟨eqT,js,sj,norm,yz,zy,factor,hH,contraction,zero,cols⟩:=theory
  have data : ParentData p.n m s a := by
    refine ⟨e,mono,cutoff,eqT,js,sj,norm,yz,zy,factor,?_,zero,?_⟩
    · simpa only [saved] using hH
    · intro i
      obtain ⟨hy,_,act,cap⟩:=cols i
      refine ⟨hy,act,?_⟩
      have gap:gapWord s (e i)=(NLASpectralBounds.nearestGap (nodes p.n s) (e i))^2:=gaps (e i)
      have gr:= (NLASpectralBounds.nearestGap_positive_attained_minimum _ inj (e i) (NLASpectralBounds.fin_has_other_index p.order (e i))).1
      rwa [gap,Real.sqrt_sq gr.le]
  have word:=dimension_after_move p.n m a (by omega) dim (count.trans md.symm) fits eb hb
  refine ⟨_,_,a,m,ex,halted_sequence _ _ _ hb,?_,cm,pos,small,first,second,word,data,?_,tol.trans saved,br.relocate _,
    contraction,by positivity,by linarith,?_⟩
  · have qq : (p.n-m)*(p.n-m)≤p.n*p.n := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [cu,cv,qq,Nat.sub_le p.n m,Nat.zero_le (p.n^3),Nat.zero_le (p.n^2),Nat.zero_le p.n]
  · constructor
    · intro i choices
      change b.indices i=a.indices i
      apply execute_keeps_index moveProgram i _ {a with pc:=0} b _ eb
      rcases choices with rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide
    · intro i choices
      rcases choices with rfl|rfl|rfl
      · rw [sp,front];omega
      · rw [jp,front];omega
      · exact fits
    · rw [sp,jp,tp];constructor <;> omega
  · dsimp only [relocateState];rw [ks,kj,kt]
    exact ⟨eqT,js,sj,norm,zero⟩

end NLARootIndividualReference
end

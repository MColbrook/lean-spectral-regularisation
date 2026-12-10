module


public import SpectralRegularisation.Implementation.RootAssemblyParentDataWork
public import SpectralRegularisation.Implementation.RootAssemblyChildReceiverWork
public import SpectralRegularisation.Implementation.RootAssemblyStoredChildABIWork
public import SpectralRegularisation.Implementation.RootAssemblyChildCropWork
public import SpectralRegularisation.Implementation.RootAssemblyChildPacketWork
public import SpectralRegularisation.Implementation.RootAssemblyChildEncodingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootAssemblyChildReceiver
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyRetainedCollection
  NLARootAssemblyChildCrop NLARootAssemblyStoredChild
open scoped Matrix.Norms.L2Operator BigOperators Classical

structure OrderedPlacement (n : ℕ) (parent packed : MachineState) : Prop where
  addresses : ∀ i:ℕ,i=91063 ∨ i=91064 ∨ i=91065 → packed.indices i=parent.indices i
  spans : ∀ i:ℕ,i=91063 ∨ i=91064 ∨ i=91065 → parent.indices i+2*(n*n)≤parent.indices 31

  ordered : parent.indices 91063+2*(n*n)≤parent.indices 91064 ∧ parent.indices 91064+2*(n*n)≤parent.indices 91065

theorem packed_ordered {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hh : δ<1/2) (flag : s.indices 120190=0) (bad : 0<s.indices 114013) :
    ∃ (t : ℕ) (o parent : MachineState) (m : ℕ),
      execute stoppedProgram t {s with pc:=0}=some o ∧ Halted stoppedProgram o ∧ t≤2250*(n+1)^3 ∧
      m+s.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ n-m≤paperM n 0 ∧ (n-m)^1000≤n^947 ∧
      ParentData n m s parent ∧ OrderedPlacement n parent o ∧ parent.registers 90000=δ ∧ Receiver n m parent o ∧
      ‖childMatrix n m parent‖≤1 ∧ 0<δ/64 ∧ δ/64<1/2 ∧
      let S:=readMatrix o.memory (parent.indices 91063) n
      let J:=readMatrix o.memory (parent.indices 91064) n
      let T:=readMatrix o.memory (parent.indices 91065) n
      T=J*matrix n s 120001*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧
      (∀ a b : Fin n,m ≤ a.val → b.val<m → T a b=0) := by
  obtain ⟨u,a,m,e,ea,ha,cu,dim,count,tol,sp,jp,tp,front,md,pos,small,mb,powb,cm,mono,cutoff,theory⟩:=
    child_on_stop_ready res hn hA hd hh flag bad
  have fits : a.indices 91065+2*(n*n)≤a.indices 31 := by rw [tp,front];omega
  obtain ⟨v,b,eb,hb,cv,br⟩:=move n m a (by omega) dim (count.trans md.symm) fits
  have ex:=execute_sequence dispatched moveProgram {s with pc:=0} a b u v ea ha eb
  have keep (z : ℕ) (hz : z+2*(n*n)≤a.indices 31) :
      readMatrix b.memory z n=readMatrix a.memory z n := by
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n z (packet n (a.indices 31))
    · unfold packet;omega
    · intro j hj;exact br.frame j (Or.inl hj)
  have ks:=keep (a.indices 91063) (by rw [sp,front];omega)
  have kj:=keep (a.indices 91064) (by rw [jp,front];omega)
  have kt:=keep (a.indices 91065) fits
  obtain ⟨eqT,js,sj,norm,yz,zy,factor,hH,contraction,zero,cols⟩:=theory
  have data : ParentData n m s a := by
    refine ⟨e,mono,cutoff,eqT,js,sj,norm,yz,zy,factor,?_,zero,?_⟩
    · simpa only [res.saved_delta] using hH
    · intro i
      obtain ⟨hy,_,act,cap⟩:=cols i
      exact ⟨hy,act,cap⟩
  refine ⟨_,_,a,m,ex,halted_sequence _ _ _ hb,?_,cm,pos,small,mb,powb,data,?_,tol,br.relocate _,
    contraction,by positivity,by linarith,?_⟩
  · have qq : (n-m)*(n-m)≤n*n := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [cu,cv,qq,Nat.sub_le n m,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]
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

end NLARootAssemblyChildReceiver
end

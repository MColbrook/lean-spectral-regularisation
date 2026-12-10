module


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

/-- Matrices in the parent state recorded at child entry; the retained embedding
is measured by the selector's actual squared-score comparison. -/
def ParentData (n m : ℕ) (s parent : MachineState) : Prop :=
  ∃ e : Fin m ↪ Fin n, StrictMono e ∧
    (∀ k : Fin n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
    let B:=matrix n s 120001
    let S:=readMatrix parent.memory (parent.indices 91063) n
    let J:=readMatrix parent.memory (parent.indices 91064) n
    let T:=readMatrix parent.memory (parent.indices 91065) n
    let Y:=J*matrix n s 120002
    let Z:=matrix n s 120003*S
    let H:=T.submatrix (trailing n m) (trailing n m)
    T=J*B*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧ Y*Z=1 ∧ Z*Y=1 ∧
    T=Y*diagonal (nodes n s)*Z ∧ ‖H‖≤1.02*(1+s.registers 90000/3) ∧
    (∀ a b : Fin n,m≤a.val → b.val<m → T a b=0) ∧
    ∀ i:Fin m,let P:=basisProjector Y Z (e i)
      (∀ a:Fin n,m≤a.val → Y a (e i)=0) ∧
      P*T=nodes n s (e i) • P ∧ ‖P‖≤1.02*s.registers 114001*Real.sqrt (gapWord s (e i))

theorem packed_with_decomposition {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hh : δ<1/2) (flag : s.indices 120190=0) (bad : 0<s.indices 114013) :
    ∃ (t : ℕ) (o parent : MachineState) (m : ℕ),
      execute stoppedProgram t {s with pc:=0}=some o ∧ Halted stoppedProgram o ∧ t≤2250*(n+1)^3 ∧
      m+s.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ n-m≤paperM n 0 ∧ (n-m)^1000≤n^947 ∧
      ParentData n m s parent ∧ parent.registers 90000=δ ∧ Receiver n m parent o ∧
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
  refine ⟨_,_,a,m,ex,halted_sequence _ _ _ hb,?_,cm,pos,small,mb,powb,data,tol,br.relocate _,
    contraction,by positivity,by linarith,?_⟩
  · have qq : (n-m)*(n-m)≤n*n := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [cu,cv,qq,Nat.sub_le n m,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]
  · dsimp only [relocateState];rw [ks,kj,kt]
    exact ⟨eqT,js,sj,norm,zero⟩

end NLARootAssemblyChildReceiver
end

module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenInstalledPacketWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedRecursivePacketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyRetainedCollection
  NLARootAssemblyChildCrop NLARootAssemblyStoredChild NLARootAssemblyChildReceiver NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators Classical

/-- Matrix facts for the original frozen labels after reducing a normalized
corrected reference. Both sides of each equality can be read from the same
saved parent or corrected state. -/
def FrozenParentData (p:Parameters) (flags:Finset (Fin p.n)) (m:ℕ) (s a:MachineState):Prop :=
  ∃ e:Fin m ↪ Fin p.n, StrictMono e ∧ (∀ i:Fin p.n,(∃ k,e k=i) ↔ i∉flags) ∧
  let S:=readMatrix a.memory (a.indices 91063) p.n
  let J:=readMatrix a.memory (a.indices 91064) p.n
  let T:=readMatrix a.memory (a.indices 91065) p.n
  let Y:=J*matrix p.n s 120002
  let Z:=matrix p.n s 120003*S
  let Hc:=T.submatrix (trailing p.n m) (trailing p.n m)
  T=J*matrix p.n s 120001*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧ Y*Z=1 ∧ Z*Y=1 ∧
    T=Y*diagonal (nodes p.n s)*Z ∧ ‖Hc‖≤1.02*(1+p.delta/3) ∧
    (∀ i j:Fin p.n,m ≤ i.val → j.val<m → T i j=0) ∧
    ∀ i:Fin m, let P:=basisProjector Y Z (e i)
      (∀ a:Fin p.n,m ≤ a.val → Y a (e i)=0) ∧ (∀ a b:Fin p.n,m ≤ a.val → P a b=0) ∧
      P*T=nodes p.n s (e i) • P ∧ ‖P‖≤1.02*Q p*NLASpectralBounds.nearestGap (nodes p.n s) (e i)

/-- The live correction packet, original score list, and true updated gap
bounds give an actual recursive ABI packet with H/2, delta/64 and both
depth-specific dimension bills. -/
theorem frozen_recursive_packet {p:Parameters} {A:CMatrix p.n} {s:MachineState} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)}
    (I:FrozenInstalled p A scores flags s) (normA:‖A‖≤1) (acc:accelerated p)
    (nonneg:∀ i,0≤scores i) (marked:∀ i,i∈flags ↔ 4*M p<scores i) (saved:s.registers 90000=p.delta)
    (positive:0<flags.card) (bound:flags.card≤paperM p.n p.depth):
    ∃ (t:ℕ) (o parent:MachineState) (m:ℕ),
      execute roundPacket t {s with pc:=0}=some o ∧ Halted roundPacket o ∧ t≤2250*(p.n+1)^3 ∧
      m+flags.card=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.depth=0 → (p.n-m)^1000≤p.n^947) ∧ (p.depth=1 → (p.n-m)^50≤p.n^39) ∧
      o.indices 150083=p.n-m ∧ FrozenParentData p flags m s parent ∧ OrderedPlacement p.n parent o ∧
      parent.registers 90000=p.delta ∧ Receiver p.n m parent o ∧ ‖childMatrix p.n m parent‖≤1 ∧ 0<p.delta/64 ∧ p.delta/64<1/2:=by
  have hd:=p.delta_positive
  have hh:=p.delta_half
  obtain ⟨less,first,second⟩:=current_child_size acc bound
  obtain ⟨u,a,m,e,ea,ha,cu,dim,count,tol,sp,jp,tp,front,md,pos,small,cm,mono,selected,eqT,js,sj,nrm,yz,zy,spec,hH,contraction,zero,cols⟩:=
    child_from_frozen_batch s scores flags (NLASpectralBounds.nearestGap (nodes p.n s))
      I.dimension I.span normA hh I.close I.inverse I.diagonalization nonneg marked I.threshold I.scores I.count positive less I.cap
  have fits:a.indices 91065+2*(p.n*p.n)≤a.indices 31:=by rw [tp,front];omega
  have eqword:a.indices 114013=p.n-m:=count.trans (I.count.trans md.symm)
  obtain ⟨v,b,eb,hb,cv,br⟩:=move p.n m a (by omega) dim eqword fits
  have ex:=execute_sequence core moveProgram {s with pc:=0} a b u v ea ha eb
  have word:=dimension_after_move p.n m a (by omega) dim eqword fits eb hb
  refine ⟨_,_,a,m,ex,halted_sequence _ _ _ hb,?_,cm,pos,small,fun h=>by rw [md];exact first h,
    fun h=>by rw [md];exact second h,word,?_,?_,tol.trans saved,br.relocate _,contraction,by positivity,by linarith⟩
  · have qq:(p.n-m)*(p.n-m)≤p.n*p.n:=Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [cu,cv,qq,Nat.sub_le p.n m,Nat.zero_le (p.n^3),Nat.zero_le (p.n^2),Nat.zero_le p.n]
  · exact ⟨e,mono,selected,eqT,js,sj,nrm,yz,zy,spec,hH,zero,cols⟩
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
end NLARootIndividualReference
end

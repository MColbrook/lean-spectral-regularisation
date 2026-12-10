module

public import SpectralRegularisation.Implementation.RootAssemblyObservedPacketFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyPhysicalDescentWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1400000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyRetainedCollection
  NLARootAssemblyChildCrop NLARootAssemblyStoredChild NLARootAssemblyChildReceiver NLARootAssemblyGridOrigin
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent
open scoped Matrix.Norms.L2Operator BigOperators Classical

def roundDescent (l k:Fin 4):=sequenceProgram (instructions l 0 roundPacket) (descend l k)

/-- The actual corrected rescan is packed on lane l, with the literal input
of the smaller child installed on the distinct clean lane k. -/
theorem current_private_descent (l k:Fin 4) (ne:l≠k) (a:ℕ) {p:Parameters} {A base:CMatrix p.n}
    {j scanTime:ℕ} {before r s phys:MachineState} {old:ℕ→ℝ}
    (h:RoundObservation p A base j before r s) (ctl:RoundControls p before)
    (scan:execute secondSelector scanTime {before with pc:=0}=some s) (halted:Halted secondSelector s)
    (acc:accelerated p) (flag:s.indices 114016=0) (bad:0<s.indices 114013)
    (virt : Sim l (a+l.val) old {s with pc:=0} {phys with pc:=0}) (fresh : Clean k a phys) :
    ∃ (t m : ℕ) (f parent packed : MachineState),
     execute (roundDescent l k) t {phys with pc:=0}=some f ∧ Halted (roundDescent l k) f ∧
     t≤6900*(p.n+1)^3 ∧ m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.depth=0 → (p.n-m)^1000≤p.n^947) ∧ (p.depth=1 → (p.n-m)^50≤p.n^39) ∧
     f.indices (bank l 150083)=p.n-m ∧ ParentData p.n m s parent ∧ OrderedPlacement p.n parent packed ∧ Receiver p.n m parent packed ∧ ‖childMatrix p.n m parent‖≤1 ∧ 0<p.delta/64 ∧ p.delta/64<1/2 ∧
     Sim k (a+k.val) f.memory (initialState (p.n-m) (childMatrix p.n m parent) (p.delta/64)) {f with pc:=0} ∧
     (∀ i,f.memory (a+l.val+4*i)=packed.memory i) ∧ (∀ i,f.indices (bank l i)=packed.indices i) ∧
     (∀ i,f.registers (bank l i)=packed.registers i) ∧
     (∀ j : Fin 4,j≠l → j≠k → Holds j a phys f) ∧
     (Snapshot p.n s packed ∧ packed.indices 120002=s.indices 120002 ∧ packed.indices 120003=s.indices 120003) ∧
     let S:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91063) p.n
     let J:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91064) p.n
     let T:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91065) p.n
     T=J*NLARootLiteralFirstSelection.matrix p.n s 120001*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧
      (∀ i j : Fin p.n,m ≤ i.val → j.val < m → T i j=0) := by
  obtain ⟨u,o,parent,m,ex,halt,cost,cm,pos,small,powb,powc,sd,data,place,tol,receiver,norm,hδ,hδ',pr⟩:=
    current_recursive_packet h ctl scan halted acc flag bad
  have snap:=current_packet_snapshot h acc flag bad ex halt
  obtain ⟨v,ev,hv,sv,frames⟩:=run_private l a roundPacket {s with pc:=0} {phys with pc:=0} o u virt ex halt
  have clean : Clean k a v:=fresh.of_holds ⟨(frames k ne.symm).memory,(frames k ne.symm).indices,(frames k ne.symm).reals⟩
  obtain ⟨w,ew,hw,sw,other⟩:=start_child l k ne a (p.n-m) (o.indices 150087) (childMatrix p.n m parent) (p.delta/64) v
    sv.offset sv.stride (sv.idx _) ((sv.idx _).trans sd) (by
      intro i hi
      rw [sv.memory]
      simpa only [tol] using receiver.input i hi) clean
  have combined:=execute_sequence (instructions l 0 roundPacket) (descend l k) {phys with pc:=0} v w
    _ _ ev hv ew
  let f:=relocateState (instructions l 0 roundPacket).length w
  have ch : Sim k (a+k.val) f.memory (initialState (p.n-m) (childMatrix p.n m parent) (p.delta/64)) {f with pc:=0}:=
    {sw with outside:=fun _ _=>rfl}
  refine ⟨_,m,f,parent,o,combined,halted_sequence _ _ _ hw,?_,cm,pos,small,powb,powc,((other l ne).indices _).trans ((sv.idx _).trans sd),data,place,receiver,norm,hδ,hδ',ch,
    fun i=>((other l ne).memory i).trans (sv.memory i),fun i=>((other l ne).indices i).trans (sv.idx i),
    fun i=>((other l ne).reals i).trans (sv.regs i),fun j hj h'=> let h:=(frames j hj).trans (other j h'); ⟨h.memory,h.indices,h.reals⟩,snap,pr⟩
  have prod : (p.n-m)*(p.n-m) ≤ p.n*p.n := Nat.mul_le_mul (by omega) (by omega)
  unfold NLALiteralInputCopy.length
  nlinarith only [cost,prod,Nat.zero_le p.n,Nat.zero_le (p.n*p.n),Nat.zero_le (p.n^3)]

end NLARootIndividualReference
end

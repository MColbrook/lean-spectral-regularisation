module


public import SpectralRegularisation.Implementation.RootAssemblyPhysicalDescentWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalSnapshotWork
public import SpectralRegularisation.Implementation.RootAssemblyStoppedDimensionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPhysicalChild
open scoped Matrix.Norms.L2Operator

/-- The private transfer of the earlier packet routine, retaining its inspected selector memory frame. -/
theorem packet_child_snapshot (l k : Fin 4) (ne : l≠k) (a : ℕ) {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s phys : MachineState} {old : ℕ→ℝ}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hu : δ<1/2) (flag : s.indices 120190=0) (bad : 0<s.indices 114013)
    (virt : Sim l (a+l.val) old {s with pc:=0} {phys with pc:=0}) (fresh : Clean k a phys) :
    ∃ (t m : ℕ) (f parent packed : MachineState),
     execute (packetProgram l k) t {phys with pc:=0}=some f ∧ Halted (packetProgram l k) f ∧
     t≤6900*(n+1)^3 ∧ m+s.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ (n-m)^1000≤n^947 ∧
     f.indices (bank l 150083)=n-m ∧ Receiver n m parent packed ∧ ‖childMatrix n m parent‖≤1 ∧ 0<δ/64 ∧ δ/64<1/2 ∧
     Sim k (a+k.val) f.memory (initialState (n-m) (childMatrix n m parent) (δ/64)) {f with pc:=0} ∧
     (∀ i,f.memory (a+l.val+4*i)=packed.memory i) ∧ (∀ i,f.indices (bank l i)=packed.indices i) ∧
     (∀ i,f.registers (bank l i)=packed.registers i) ∧
     (∀ j : Fin 4,j≠l → j≠k → Holds j a phys f) ∧
     NLARootAssemblyGridOrigin.Snapshot n s packed ∧
     let S:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91063) n
     let J:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91064) n
     let T:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91065) n
     T=J*NLARootLiteralFirstSelection.matrix n s 120001*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧
      (∀ i j : Fin n,m ≤ i.val → j.val < m → T i j=0) := by
  obtain ⟨u,o,parent,m,ex,halt,cost,cm,pos,small,_,powb,tol,receiver,norm,hδ,hδ',pr⟩:=
    packed_on_stop res hn hA hd hu flag bad
  have snap:=NLARootAssemblyGridOrigin.stopped_snapshot res hn hA hd hu flag bad ex halt
  have dword:=stored_dimension res hn hA hd hu flag bad ex halt
  have sd : o.indices 150083=n-m:=by omega
  obtain ⟨v,ev,hv,sv,frames⟩:=run_private l a stoppedProgram {s with pc:=0} {phys with pc:=0} o u virt ex halt
  have clean : Clean k a v:=fresh.of_holds ⟨(frames k ne.symm).memory,(frames k ne.symm).indices,(frames k ne.symm).reals⟩
  obtain ⟨w,ew,hw,sw,other⟩:=start_child l k ne a (n-m) (o.indices 150087) (childMatrix n m parent) (δ/64) v
    sv.offset sv.stride (sv.idx _) ((sv.idx _).trans sd) (by
      intro i hi
      rw [sv.memory]
      simpa only [tol] using receiver.input i hi) clean
  have combined:=execute_sequence (instructions l 0 stoppedProgram) (descend l k) {phys with pc:=0} v w
    _ _ ev hv ew
  let f:=relocateState (instructions l 0 stoppedProgram).length w
  have ch : Sim k (a+k.val) f.memory (initialState (n-m) (childMatrix n m parent) (δ/64)) {f with pc:=0}:=
    {sw with outside:=fun _ _=>rfl}
  refine ⟨_,m,f,parent,o,combined,halted_sequence _ _ _ hw,?_,cm,pos,small,powb,((other l ne).indices _).trans ((sv.idx _).trans sd),receiver,norm,hδ,hδ',ch,
    fun i=>((other l ne).memory i).trans (sv.memory i),fun i=>((other l ne).indices i).trans (sv.idx i),
    fun i=>((other l ne).reals i).trans (sv.regs i),fun j hj h'=> let h:=(frames j hj).trans (other j h'); ⟨h.memory,h.indices,h.reals⟩,snap,pr⟩
  have prod : (n-m)*(n-m) ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
  unfold NLALiteralInputCopy.length
  nlinarith only [cost,prod,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n^3)]

end NLARootAssemblyPrivateDescent
end

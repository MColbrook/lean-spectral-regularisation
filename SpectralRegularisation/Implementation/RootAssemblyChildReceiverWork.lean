module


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

def moveProgram : Program := sequenceProgram cropProgram NLARootAssemblyChildPacket.finishProgram
def stoppedProgram : Program := sequenceProgram dispatched moveProgram

def childMatrix (n m : ℕ) (s : MachineState) : CMatrix (n-m) :=
  (1/2:ℂ) • (readMatrix s.memory (s.indices 91065) n).submatrix (trailing n m) (trailing n m)

structure Receiver (n m : ℕ) (s o : MachineState) : Prop where
  pointer : o.indices 150087=packet n (s.indices 31)
  frontier : o.indices 31=packet n (s.indices 31)+2+2*((n-m)*(n-m))
  matrix : readMatrix o.memory (o.indices 150087+2) (n-m)=childMatrix n m s
  input : ∀ i,i<2*((n-m)*(n-m))+2 →
    o.memory (o.indices 150087+i)=(initialState (n-m) (childMatrix n m s) (s.registers 90000/64)).memory i
  frame : ∀ i,i<packet n (s.indices 31) ∨ packet n (s.indices 31)+2+2*((n-m)*(n-m))≤ i →
    o.memory i=s.memory i

theorem Receiver.relocate {n m : ℕ} {a b : MachineState} (r : Receiver n m a b) (shift : ℕ) :
    Receiver n m a (relocateState shift b) :=
  ⟨r.pointer,r.frontier,r.matrix,r.input,r.frame⟩

theorem move (n m : ℕ) (s : MachineState) (hm : m≤n) (nn : s.indices 0=n) (dd : s.indices 114013=n-m)
    (bound : s.indices 91065+2*(n*n)≤s.indices 31) :
    ∃ t o,execute moveProgram t {s with pc:=0}=some o ∧ Halted moveProgram o ∧
      t≤30*((n-m)*(n-m))+16*(n-m)+66 ∧ Receiver n m s o := by
  let base:=packet n (s.indices 31)
  obtain ⟨u,a,ea,ha,cu,ar⟩:=crop n m s hm nn dd bound
  obtain ⟨v,b,eb,hb,cv,br⟩:=NLARootAssemblyChildPacket.finish (n-m) base a ar.dimension ar.pointer
  have ex:=execute_sequence cropProgram NLARootAssemblyChildPacket.finishProgram {s with pc:=0} a b u v ea ha eb
  have matrix : readMatrix b.memory (base+2) (n-m)=childMatrix n m s := by
    rw [br.matrix,ar.matrix];rfl
  have tolerance : b.memory (base+1)=s.registers 90000/64 := br.tolerance.trans (by rw [ar.delta])
  refine ⟨_,_,ex,halted_sequence _ _ _ hb,?_,br.pointer,br.frontier,?_,?_,?_⟩
  · nlinarith only [cu,cv]
  · change readMatrix b.memory (b.indices 150087+2) (n-m)=_
    rw [br.pointer];exact matrix
  · intro i hi
    change b.memory (b.indices 150087+i)=_
    rw [br.pointer]
    exact NLARootAssemblyChildEncoding.agrees _ _ _ _ _ br.dimension tolerance matrix i hi
  · intro i hi
    apply Eq.trans (br.parent_memory i hi)
    exact ar.frame i (by dsimp [base] at *;omega)

/-- This fixed program, starting at the first accepted nonterminal selector state, physically
packs the recursive literal input. Its undisturbed prefix still holds S, J and T. -/
theorem packed_on_stop {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hh : δ<1/2) (flag : s.indices 120190=0) (bad : 0<s.indices 114013) :
    ∃ (t : ℕ) (o parent : MachineState) (m : ℕ),
      execute stoppedProgram t {s with pc:=0}=some o ∧ Halted stoppedProgram o ∧ t≤2250*(n+1)^3 ∧
      m+s.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ n-m≤paperM n 0 ∧ (n-m)^1000≤n^947 ∧
      parent.registers 90000=δ ∧ Receiver n m parent o ∧
      ‖childMatrix n m parent‖≤1 ∧ 0<δ/64 ∧ δ/64<1/2 ∧
      let S:=readMatrix o.memory (parent.indices 91063) n
      let J:=readMatrix o.memory (parent.indices 91064) n
      let T:=readMatrix o.memory (parent.indices 91065) n
      T=J*matrix n s 120001*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧
      (∀ a b : Fin n,m ≤ a.val → b.val<m → T a b=0) := by
  obtain ⟨u,a,m,e,ea,ha,cu,dim,count,tol,sp,jp,tp,front,md,pos,small,mb,powb,cm,_,_,theory⟩:=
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
  obtain ⟨eqT,js,sj,norm,_,_,_,_,contraction,zero,_⟩:=theory
  refine ⟨_,_,a,m,ex,halted_sequence _ _ _ hb,?_,cm,pos,small,mb,powb,tol,br.relocate _,
    contraction,by positivity,by linarith,?_⟩
  · have qq : (n-m)*(n-m)≤n*n := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [cu,cv,qq,Nat.sub_le n m,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]
  · dsimp only [relocateState];rw [ks,kj,kt]
    exact ⟨eqT,js,sj,norm,zero⟩

end NLARootAssemblyChildReceiver
end

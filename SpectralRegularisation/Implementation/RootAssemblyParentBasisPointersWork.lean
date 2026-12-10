module


public import SpectralRegularisation.Implementation.RootAssemblyParentReturnAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyParentOrderedPlacementWork
public import SpectralRegularisation.Implementation.RootAssemblyParentPlacedWork
public import SpectralRegularisation.Implementation.RootAssemblyTrailingWriteArgsWork
public import SpectralRegularisation.Implementation.RootAssemblyParentDataWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalShiftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPhysicalChild
open scoped Matrix.Norms.L2Operator
open NLARootAssemblyChildReceiver


end NLARootAssemblyPrivateDescent

namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation
structure BasisSnapshot (n:ℕ) (s o:MachineState) extends Snapshot n s o where
  xptr:o.indices 120002=s.indices 120002
  wptr:o.indices 120003=s.indices 120003

structure BasisCarried (n:ℕ) (s o:MachineState) extends Carried n s o where
  xptr:o.indices 120002=s.indices 120002
  wptr:o.indices 120003=s.indices 120003
end NLARootAssemblyGridOrigin

namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPhysicalChild
open scoped Matrix.Norms.L2Operator
open NLARootAssemblyChildReceiver
theorem packet_basis_ordered (l k : Fin 4) (ne : l≠k) (a : ℕ) {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s phys : MachineState} {old : ℕ→ℝ}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hu : δ<1/2) (flag : s.indices 120190=0) (bad : 0<s.indices 114013)
    (virt : Sim l (a+l.val) old {s with pc:=0} {phys with pc:=0}) (fresh : Clean k a phys) :
    ∃ (t m : ℕ) (f parent packed : MachineState),
     execute (packetProgram l k) t {phys with pc:=0}=some f ∧ Halted (packetProgram l k) f ∧
     t≤6900*(n+1)^3 ∧ m+s.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ (n-m)^1000≤n^947 ∧
     f.indices (bank l 150083)=n-m ∧ ParentData n m s parent ∧ OrderedPlacement n parent packed ∧ Receiver n m parent packed ∧ ‖childMatrix n m parent‖≤1 ∧ 0<δ/64 ∧ δ/64<1/2 ∧
     Sim k (a+k.val) f.memory (initialState (n-m) (childMatrix n m parent) (δ/64)) {f with pc:=0} ∧
     (∀ i,f.memory (a+l.val+4*i)=packed.memory i) ∧ (∀ i,f.indices (bank l i)=packed.indices i) ∧
     (∀ i,f.registers (bank l i)=packed.registers i) ∧
     (∀ j : Fin 4,j≠l → j≠k → Holds j a phys f) ∧
     NLARootAssemblyGridOrigin.BasisSnapshot n s packed ∧
     let S:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91063) n
     let J:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91064) n
     let T:=NLAMatrixMemoryRefinement.readMatrix packed.memory (parent.indices 91065) n
     T=J*NLARootLiteralFirstSelection.matrix n s 120001*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧
      (∀ i j : Fin n,m ≤ i.val → j.val < m → T i j=0) := by
  obtain ⟨u,o,parent,m,ex,halt,cost,cm,pos,small,_,powb,data,place,tol,receiver,norm,hδ,hδ',pr⟩:=
    packed_ordered res hn hA hd hu flag bad
  have snap:=NLARootAssemblyGridOrigin.stopped_snapshot res hn hA hd hu flag bad ex halt
  have keepPtr (i:ℕ) (hi:i=120002 ∨ i=120003):o.indices i=s.indices i:=by
    apply execute_keeps_index _ i u {s with pc:=0} o _ ex
    rcases hi with rfl|rfl <;> unfold programKeepsIndex <;> decide
  have basisSnap:NLARootAssemblyGridOrigin.BasisSnapshot n s o:=⟨snap,keepPtr _ (Or.inl rfl),keepPtr _ (Or.inr rfl)⟩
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
  refine ⟨_,m,f,parent,o,combined,halted_sequence _ _ _ hw,?_,cm,pos,small,powb,((other l ne).indices _).trans ((sv.idx _).trans sd),data,place,receiver,norm,hδ,hδ',ch,
    fun i=>((other l ne).memory i).trans (sv.memory i),fun i=>((other l ne).indices i).trans (sv.idx i),
    fun i=>((other l ne).reals i).trans (sv.regs i),fun j hj h'=> let h:=(frames j hj).trans (other j h'); ⟨h.memory,h.indices,h.reals⟩,basisSnap,pr⟩
  have prod : (n-m)*(n-m) ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
  unfold NLALiteralInputCopy.length
  nlinarith only [cost,prod,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n^3)]


end NLARootAssemblyPrivateDescent

namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateEntry
open scoped Matrix.Norms.L2Operator
open NLARootAssemblyChildReceiver

theorem literal_basis_ordered :
    ∃ (seed first : Program) (K : ℝ),0<K ∧ first=selectProgram (NLARootLiteralFirstSelection.program seed) ∧
    ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st : ℕ) (p : Parameters) (selected ready : MachineState),
     execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
     execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some selected ∧
     NLARootLiteralFirstSelection.Result n A δ seed p selected ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
     (∀ i,ready.indices (bank 0 i)=selected.indices i) ∧
     (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
      ∃ (t m : ℕ) (f parent packed : MachineState),
       let full:=sequenceProgram first (packetProgram 0 1)
       execute full (6*NLALiteralInputCopy.length n+17+3*st+1+t) (initialState n A δ)=some f ∧ Halted full f ∧
       t≤6900*(n+1)^3 ∧ m+selected.indices 114013=n ∧ 0<n-m ∧ n-m<n ∧ (n-m)^1000≤n^947 ∧
       f.indices (bank 0 150083)=n-m ∧ ParentData n m selected parent ∧ OrderedPlacement n parent packed ∧ Receiver n m parent packed ∧ ‖childMatrix n m parent‖≤1 ∧ 0<δ/64 ∧ δ/64<1/2 ∧
       Sim 1 (NLALiteralInputCopy.length n+1) f.memory
         (initialState (n-m) (childMatrix n m parent) (δ/64)) {f with pc:=0} ∧
       (∀ i,f.memory (NLALiteralInputCopy.length n+4*i)=packed.memory i) ∧
       (∀ i,f.indices (bank 0 i)=packed.indices i) ∧ (∀ i,f.registers (bank 0 i)=packed.registers i) ∧
       (∀ j : Fin 4,j≠0 → j≠1 → Clean j (NLALiteralInputCopy.length n) f) ∧ NLARootAssemblyGridOrigin.BasisSnapshot n selected packed) := by
  obtain ⟨seed,code,K,eq,hK,all⟩:=NLARootLiteralFirstSelection.exists_verified_literal_first_selection
  subst code
  let code:=NLARootLiteralFirstSelection.program seed
  refine ⟨seed,selectProgram code,K,hK,rfl,?_⟩
  intro n A δ hn hA hd hu
  let len:=NLALiteralInputCopy.length n
  let raw:=initialState n A δ
  obtain ⟨st,_,sel,p,ex,halt,res,_,_,clock⟩:=all n A δ hn hd hu hA
  obtain ⟨u,eu,hu',s0,bank0⟩:=initial_entry n A δ
  obtain ⟨v,ev,hv,sv,preserve⟩:=run_private 0 len code raw {u with pc:=0} sel st (by simpa [len] using s0) ex halt
  let first:=selectProgram code
  let ready:=relocateState entry.length v
  have t1:=execute_sequence entry (instructions 0 0 code) raw u v _ _ eu hu' ev
  have t1' : execute first (6*len+17+3*st) raw=some ready := by
    rw [show 6*len+17+3*st=(6*len+16)+1+3*st by omega]
    exact t1
  have firstH : Halted first ready:=halted_sequence _ _ _ hv
  have clean (k : Fin 4) (ne : k≠0) : Clean k len ready := by
    have old:=clean_initial n A δ u s0 bank0 k ne
    have h:=preserve k ne
    exact old.of_holds ⟨h.memory,h.indices,h.reals⟩
  refine ⟨st,p,sel,ready,t1',firstH,ex,res,clock,sv.idx,?_⟩
  intro flag bad
  have reset : Sim 0 (len+(0:Fin 4).val) u.memory {sel with pc:=0} {ready with pc:=0} :=
    {sv with pc:=rfl}
  obtain ⟨t,m,w,parent,packed,ew,hw,ct,cm,pos,small,powb,saved,data,place,r,norm,hδ,hδ',ch,pm,pi,pr,lanes,snap,_⟩:=
     packet_basis_ordered 0 1 (by decide) len res hn hA hd hu
       ((sv.idx _).symm.trans flag) (by rwa [←sv.idx]) reset (clean 1 (by decide))
  have et:=execute_sequence first (packetProgram 0 1) raw ready w _ _ t1' firstH ew
  refine ⟨t,m,_,parent,packed,et,halted_sequence _ _ _ hw,ct,cm,pos,small,powb,saved,data,place,r,norm,hδ,hδ',?_,?_,pi,pr,?_,snap⟩
  · exact {ch with pc:=rfl}
  · change ∀ i,w.memory (len+4*i)=packed.memory i
    simpa only [Fin.val_zero,Nat.add_zero] using pm
  · intro j hj hk
    have clean':=(clean j hj).of_holds (lanes j hj hk)
    exact ⟨clean'.memory,clean'.indices,clean'.reals⟩


end NLARootAssemblyPrivateDescent

namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent
open NLARootAssemblyGridOrigin
open scoped Matrix.Norms.L2Operator
open NLARootAssemblyChildReceiver

/-- Saved parent matrices and child-output storage in a private view. -/
theorem return_basis_ordered :
    ∃ (seed first child : Program) (K C : ℝ),0<K ∧ 0<C ∧
    ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st : ℕ) (p : Parameters) (selected ready : MachineState),
     execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
     execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some selected ∧
     NLARootLiteralFirstSelection.Result n A δ seed p selected ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
     (∀ i,ready.indices (bank 0 i)=selected.indices i) ∧
     (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
      ∃ (t u m : ℕ) (f parent packed : MachineState),
       let d:=n-m
       let len:=NLALiteralInputCopy.length n
       execute (firstReturn first child) ((6*len+17+3*st+1+t)+1+(3*u+1+(6*words d+21)))
         (initialState n A δ)=some f ∧ Halted (firstReturn first child) f ∧
       t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
       m+selected.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ ParentData n m selected parent ∧ Receiver n m parent packed ∧
       f.indices (bank 0 150100)=packed.indices 31 ∧ f.indices (bank 0 31)=packed.indices 31+words d ∧
       Eigensystem (childMatrix n m parent) (δ/64) (response 0 len d f) ∧
       (2≤d → 0<spectralGap (childMatrix n m parent+(response 0 len d f).perturbation)) ∧
       (∀ i,i<packed.indices 31 → f.memory (len+4*i)=packed.memory i) ∧ f.indices 0=len ∧ f.indices 2=4 ∧ (parent.indices 91063+2*(n*n)≤parent.indices 91064 ∧ parent.indices 91064+2*(n*n)≤parent.indices 91065) ∧ Access n m parent (viewpoint len f) ∧ BasisCarried n selected (viewpoint len f)) := by
  obtain ⟨seed,first,K,hK,_,all⟩:=literal_basis_ordered
  obtain ⟨child,C,hC,solves⟩:=admissible_child
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  let len:=NLALiteralInputCopy.length n
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,m,w,parent,packed,ew,hw,ct,cm,pos,small,powb,dim,data,place,r,norm,hδ,hδ',ch,pm,pi,pr,_,snap⟩:=run flag bad
  let X:=childMatrix n m parent
  let d:=n-m
  obtain ⟨u,last,ex,halt,single,cb,system,gap⟩:=solves d X (δ/64) pos norm hδ hδ'
  obtain ⟨v,ev,hv,off,stride,where_,fr,eq,frame,ix,reg⟩:=
     call_return 0 1 (by decide) len d (initialState d X (δ/64)) last w child u ch dim ex halt
  have full:=execute_sequence (sequenceProgram first (packetProgram 0 1)) (callAndReturn 0 1 child)
    (initialState n A δ) w v _ _ ew hw ev
  let f:=relocateState (sequenceProgram first (packetProgram 0 1)).length v
  have obj : response 0 len d f=decodeOutput d last.memory:=eq
  refine ⟨t,u,m,f,parent,packed,full,halted_sequence _ _ _ hv,ct,single,cb,cm,pos,small,powb,data,r,
    where_.trans (pi 31),fr.trans (congrArg (·+words d) (pi 31)),?_,?_,?_,off,stride,place.ordered,?_,?_⟩
  · rw [obj];exact system
  · rw [obj];exact gap
  · intro i hi
    have low:=frame i (by rwa [pi])
    exact low.trans (pm i)

  · let view:=viewpoint len f
    have idx (j : ℕ) (h31 : j≠31) (h150 : j≠150100) : view.indices j=packed.indices j :=
      (ix j h31 h150).trans (pi j)
    have pointer:view.indices 150100=packed.indices 31:=where_.trans (pi 31)
    have frontier:view.indices 31=packed.indices 31+words d:=fr.trans (congrArg (·+words d) (pi 31))
    have low (j : ℕ) (hj : j<packed.indices 31) : view.memory j=packed.memory j :=
      (frame j (by rwa [pi])).trans (pm j)
    have pack:=r.frontier
    unfold NLARootAssemblyChildCrop.packet at pack
    have pmem:parent.indices 31≤packed.indices 31:=by omega
    have mat (i:ℕ) (src:i=91063 ∨ i=91064 ∨ i=91065): view.indices i=parent.indices i :=
      (idx i (by rcases src with rfl|rfl|rfl <;> decide) (by rcases src with rfl|rfl|rfl <;> decide)).trans (place.addresses i src)
    refine ⟨(idx 150082 (by decide) (by decide)).trans snap.saved,
      (idx 114013 (by decide) (by decide)).trans (snap.bad.trans (by omega)),mat,place.spans,?_,?_,?_,?_⟩
    · rw [frontier];omega
    · intro j hj
      exact (low j (hj.trans_le pmem)).trans (r.frame j (Or.inl (by unfold NLARootAssemblyChildCrop.packet;omega)))
    · change NLARootAssemblyShiftWrite.startWord n (n-m) (view.indices 91065)+2*n*(n-m)≤view.indices 150100
      rw [mat 91065 (Or.inr (Or.inr rfl)),pointer]
      have fits:=place.spans 91065 (Or.inr (Or.inr rfl))
      have hm:m≤n:=by omega
      have split:m+(n-m)=n:=by omega
      have addr:NLARootAssemblyShiftWrite.startWord n (n-m) (parent.indices 91065)+2*n*(n-m)=
          parent.indices 91065+2*(n*n)+2*m:=by
        unfold NLARootAssemblyShiftWrite.startWord
        rw [show n-(n-m)=m by omega]
        nlinarith only [congrArg (fun x:ℕ=>2*n*x) split]
      rw [addr];omega
    · rw [pointer,frontier]

  · let view:=viewpoint len f
    have idx (j : ℕ) (h31 : j≠31) (h150 : j≠150100) : view.indices j=packed.indices j :=
      (ix j h31 h150).trans (pi j)
    have rr (j : ℕ) : view.registers j=packed.registers j := (reg j).trans (pr j)
    have pointer : view.indices 150100=packed.indices 31:=where_.trans (pi 31)
    have frontier : view.indices 31=packed.indices 31+words d:=fr.trans (congrArg (·+words d) (pi 31))
    have low (j : ℕ) (hj : j<packed.indices 31) : view.memory j=packed.memory j :=
      (frame j (by rwa [pi])).trans (pm j)
    have bad : view.indices 114013=sel.indices 114013:=(idx 114013 (by decide) (by decide)).trans snap.bad
    have order : d=sel.indices 114013:=by dsimp [d];omega
    refine ⟨?_,(idx 120002 (by decide) (by decide)).trans snap.xptr,(idx 120003 (by decide) (by decide)).trans snap.wptr⟩
    refine ⟨(idx 150082 (by decide) (by decide)).trans snap.saved,bad,
      (idx 120004 (by decide) (by decide)).trans snap.nodes,(idx 114011 (by decide) (by decide)).trans snap.scores,
      (rr 114001).trans snap.cutoff,(rr 90000).trans snap.tolerance,snap.frontier.trans (frontier ▸ Nat.le_add_right _ _),?_,?_⟩
    · intro j hj;exact (low j (hj.trans_le snap.frontier)).trans (snap.protectedMemory j hj)
    · change view.indices 150100+2*(view.indices 114013*view.indices 114013)+2*view.indices 114013≤view.indices 31
      rw [pointer,frontier,bad,←order]
      unfold words;omega


end NLARootAssemblyPrivateReturn


end

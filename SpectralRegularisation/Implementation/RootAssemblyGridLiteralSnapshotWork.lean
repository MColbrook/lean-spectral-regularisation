module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralPhysicalChildWork
public import SpectralRegularisation.Implementation.RootAssemblyGridPacketSnapshotWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateEntry
open scoped Matrix.Norms.L2Operator

/-- The literal selector and child entry, with the original retained-label and old-spectrum memory preserved. -/
theorem literal_child_snapshot :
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
       f.indices (bank 0 150083)=n-m ∧ Receiver n m parent packed ∧ ‖childMatrix n m parent‖≤1 ∧ 0<δ/64 ∧ δ/64<1/2 ∧
       Sim 1 (NLALiteralInputCopy.length n+1) f.memory
         (initialState (n-m) (childMatrix n m parent) (δ/64)) {f with pc:=0} ∧
       (∀ i,f.memory (NLALiteralInputCopy.length n+4*i)=packed.memory i) ∧
       (∀ i,f.indices (bank 0 i)=packed.indices i) ∧ (∀ i,f.registers (bank 0 i)=packed.registers i) ∧
       (∀ j : Fin 4,j≠0 → j≠1 → Clean j (NLALiteralInputCopy.length n) f) ∧ NLARootAssemblyGridOrigin.Snapshot n selected packed) := by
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
  obtain ⟨t,m,w,parent,packed,ew,hw,ct,cm,pos,small,powb,saved,r,norm,hδ,hδ',ch,pm,pi,pr,lanes,snap,_⟩:=
     packet_child_snapshot 0 1 (by decide) len res hn hA hd hu
       ((sv.idx _).symm.trans flag) (by rwa [←sv.idx]) reset (clean 1 (by decide))
  have et:=execute_sequence first (packetProgram 0 1) raw ready w _ _ t1' firstH ew
  refine ⟨t,m,_,parent,packed,et,halted_sequence _ _ _ hw,ct,cm,pos,small,powb,saved,r,norm,hδ,hδ',?_,?_,pi,pr,?_,snap⟩
  · exact {ch with pc:=rfl}
  · change ∀ i,w.memory (len+4*i)=packed.memory i
    simpa only [Fin.val_zero,Nat.add_zero] using pm
  · intro j hj hk
    have clean':=(clean j hj).of_holds (lanes j hj hk)
    exact ⟨clean'.memory,clean'.indices,clean'.reals⟩

end NLARootAssemblyPrivateDescent
end

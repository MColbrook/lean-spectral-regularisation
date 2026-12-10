module

public import SpectralRegularisation.Implementation.RootAssemblyQRStoredBothFactorsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRSortedFactorizationArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRActualBothFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRWholeProtectedRegistersWork
public import SpectralRegularisation.Implementation.RootAssemblyQRRouterSourceViewWork
public import SpectralRegularisation.Implementation.RootAssemblyQRSavedDenseFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

theorem both_actual_sorted_banks_with_arena {p:Parameters} {A base:CMatrix p.n} {k frozen:ℕ} {original ready flagState:MachineState}
    (obs:RoundObservation p A base k original ready flagState) (flag:flagState.indices 114016=2)
    (s:MachineState) (pc:s.pc=0) (dimension:s.indices 0=p.n)
    (view:SourceView p.n (fun i:Fin p.n=>recordLevel p.L (weight ready i)) (physicalX p.n original) (physicalW p.n original)
      (physicalValues p.n original) frozen s):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let bits:=fun i=>2^orderedLevel levels i
    let x:=fun left i=>observedSource left (physicalX p.n original) (physicalW p.n original) (sortedPermutation levels i)
    ∃ (ticks:ℕ) (f:MachineState) (Q R U V:CMatrix p.n),execute bothSortedFactors ticks s=some f ∧ Halted bothSortedFactors f ∧
      ticks≤160000000*p.n^2*p.L+6 ∧ QRPrefix le_rfl (x false) bits Q R ∧ QRPrefix le_rfl (x true) bits U V ∧
      UnitColumns Q ∧ UnitColumns U ∧ (∀ i j:Fin p.n,bankEntry f 178240 p.n j.val i.val=Q i j) ∧
      (∀ i j:Fin p.n,bankEntry f 178241 p.n j.val i.val=R i j) ∧ DenseFactors U V f ∧
      (∀ addr:ℕ,addr<s.indices 31 → f.memory addr=s.memory addr) ∧
      SourceView p.n levels (physicalX p.n original) (physicalW p.n original) (physicalValues p.n original) frozen f ∧
      f.indices 178240+denseSize p.n≤f.indices 178241 ∧ f.indices 178241+denseSize p.n≤f.indices 31 ∧ s.indices 31≤f.indices 31 ∧ f.indices 31≤s.indices 31+200*(p.n+1)^3:=by
  intro levels bits x
  obtain ⟨t,a,Q,R,right,hright,one,cert,unit,den,words,src,dim,_,firstEnd,firstSpace⟩:=factor_actual_sorted_reference_with_arena obs flag false s pc dimension view
  let reset:MachineState:={a with pc:=0}
  let z:MachineState:={savedRight reset with pc:=0}
  have move:=save_right_factor_addresses reset rfl
  have src0:=src.transport (g:=reset) src.live (fun _ _=>rfl) (fun _ _=>rfl)
  have src1:=(routing_keeps_source src0).2
  have src2:=src1.transport (g:=z) src1.live (fun _ _=>rfl) (fun _ _=>rfl)
  have dn:z.indices 0=p.n:=by simpa [z,savedRight,reset] using dim
  obtain ⟨u,g,U,V,left,hleft,two,cert',unit',den',mem,src',_,_,endG,secondSpace⟩:=factor_actual_sorted_reference_with_arena obs flag true z rfl dn src2
  have high:=sorted_factorization_high_ports true left
  have qp:g.indices 178240=a.indices 178110:=(high _ (by decide)).trans (by simp [z,savedRight,reset])
  have rp:g.indices 178241=a.indices 178111:=(high _ (by decide)).trans (by simp [z,savedRight,reset])
  have frontier:z.indices 31=a.indices 31:=by simp [z,savedRight,reset]
  have keep (addr:ℕ) (h:addr<a.indices 31):g.memory addr=a.memory addr:=mem addr (by rw [frontier];exact h)
  obtain ⟨Qsaved,Rsaved⟩:=stored_right_dense_factors den qp rp keep
  let mid:=relocateState storeRightFactorAddresses.length g
  let out:=relocateState (sortedFactorization false).length mid
  have seq:=execute_sequence storeRightFactorAddresses (sortedFactorization true) reset (savedRight reset) g 4 u move.1 move.2 left
  have hd:=halted_sequence storeRightFactorAddresses (sortedFactorization true) g hleft
  have frame:QRTableFrame g out:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  refine ⟨_,out,Q,R,U,V,execute_sequence _ _ s a mid t (4+1+u) right hright seq,halted_sequence _ _ _ hd,by
      calc
        t+1+(4+1+u) ≤ 80000000*p.n^2*p.L+1+(4+1+80000000*p.n^2*p.L) := by omega
        _ = _ := by ring,
    cert,cert',unit,unit',Qsaved,Rsaved,dense_factors_transport den' frame,fun addr h=>(keep addr (h.trans_le firstEnd)).trans (words addr h),
    src'.transport src'.live (fun _ _=>rfl) (fun _ _=>rfl),?_,?_,?_,?_⟩
  · change g.indices 178240+denseSize p.n≤g.indices 178241
    rw [qp,rp];exact den.separate
  · change g.indices 178241+denseSize p.n≤g.indices 31
    rw [rp]
    exact den.live.trans (frontier ▸ endG)
  · change s.indices 31≤g.indices 31
    exact firstEnd.trans (frontier ▸ endG)
  · change g.indices 31≤_;rw [frontier] at secondSpace;omega
end NLARootMixedQR
end

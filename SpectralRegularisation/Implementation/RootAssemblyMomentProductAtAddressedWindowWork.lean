module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductFromSavedWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentProductAtSlotWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLARootBatch.MomentGeometry
open scoped BigOperators


theorem product_from_addressed_window (side:Bool){n d p floor record h q beta base feat:ℕ}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}(j:Fin (n-d))
    (a:MachineState)(pc:a.pc=0)(w:PublishedWindow p floor record (a.indices 31) x h j R a.memory)(address:recordOf side a=record)
    (b:ℕ)(actual:b=momentPackingBits n p)(bits:a.indices 187463=b)(mesh:a.registers 187464=groupMesh b)
    (shift:a.registers 187465=(groupMantissa b:ℝ))(radix:a.registers 187466=((2^(26*b):ℕ):ℝ))
    (addr:a.indices 192200=base)(size:a.indices 192201=productSlotSize (n-d) q)(dim:a.indices 192204=n-d)(cols:a.indices 192205=q)
    (lev:a.indices 190345=h)(rank:a.indices 190521=j.val)(num:a.indices 191112=beta)
    (featureBase:a.indices 192300=feat)(featureQ:a.indices 192302=q)(valid:beta<q)
    (whereLive:fSlot feat (n-d) q h j.val+2*(w.cols.length*q)≤a.indices 31)(fresh:a.indices 31≤productSlotAddress base (n-d) q h j.val beta)
    (F:ℕ→ℂ)(input:∀i,i<w.cols.length → NLAPolynomialDegree.readComplex a.memory (fSlot feat (n-d) q h j.val) (i*q+beta)=F i)
    (bound:∀i,i<w.cols.length → ‖F i‖≤2):
    let B:=productSlotAddress base (n-d) q h j.val beta
    ∃t f,execute (singleCachedProduct side) t a=some f ∧ Halted (singleCachedProduct side) f ∧
      t≤99*Nat.clog 2 (a.indices 31+1)+190+productBill w.rows.length w.cols.length b ∧
      f.indices 185356=B+2*q+6*w.cols.length+4*w.rows.length ∧ f.indices 31=B+2*q+6*w.cols.length+6*w.rows.length ∧
      (∀i,i<w.rows.length → ‖NLAPolynomialDegree.readComplex f.memory (B+2*q+6*w.cols.length+4*w.rows.length) i-
        (4:ℂ)*(∑z∈Finset.range w.cols.length,(⟨w.M false i z,w.M true i z⟩:ℂ)*F z)‖≤16*rowTolerance n b) ∧
      (∀z,z<B → f.memory z=a.memory z) ∧
      (∀i∈productControlPorts,i≠191110 → i≠191111 → f.indices i=a.indices i) ∧ ∀i∈productControlReals,f.registers i=a.registers i:=by
  intro B
  subst b
  obtain ⟨u,g,load,hg,price,res,_,_,_,mem,top,idx,reg⟩:=load_spatial_resident_frontier side a pc (by rw [address];exact w.packed) (by have:=w.invEnd;omega) bits mesh shift radix
  let g0:MachineState:={g with pc:=0}
  have resident:ResidentR g0 n (momentPackingBits n p) w.rows.length w.cols.length w.M:=
    transport_resident_r res (fun _ _=>rfl) (fun _ _=>rfl) le_rfl (fun _ _=>rfl)
  have keep(i:ℕ)(hi:i∈productControlPorts):g0.indices i=a.indices i:=by
    have good:∀i∈productControlPorts,178000 ≤ i ∧ i∉[190480,190482,191000,190527,190528,190529]:=by decide +kernel
    exact idx _ (good i hi).1 (good i hi).2
  obtain ⟨v,f,go,hf,cost,ans,front,values,old,iy,ry⟩:=compute_feature_product_slot g0 rfl resident
    ((keep _ (by decide)).trans addr) ((keep _ (by decide)).trans size) ((keep _ (by decide)).trans dim)
    ((keep _ (by decide)).trans cols) ((keep _ (by decide)).trans lev) ((keep _ (by decide)).trans rank)
    ((keep _ (by decide)).trans num) ((keep _ (by decide)).trans featureBase) ((keep _ (by decide)).trans featureQ) valid
    (whereLive.trans top.ge) (top ▸ fresh) F (by intro i hi;change NLAPolynomialDegree.readComplex g.memory _ _=_;rw [mem];exact input i hi) bound
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ load hg go,halted_sequence _ _ _ hf,?_,ans,front,values,?_,?_,?_⟩
  · change u+1+v≤_;omega
  · intro z hz;exact (old z hz).trans (congrFun mem z)
  · intro i hi a1 a2;exact (iy i hi a1 a2).trans (keep i hi)
  · intro i hi
    have high:∀i∈productControlReals,178000 ≤ i:=by decide +kernel
    exact (ry i hi).trans (reg i (high i hi))
end NLARootBatch.MomentConstruction
end

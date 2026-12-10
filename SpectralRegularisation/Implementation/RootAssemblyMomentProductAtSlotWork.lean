module

public import SpectralRegularisation.Implementation.RootAssemblyMomentRouteFeatureProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed
open scoped BigOperators
def runProductAtSlot:=sequenceProgram routeProductSlot sourceMomentProduct
theorem compute_feature_product_slot {N b rows w k q h j beta base feat:ℕ}{M:Bool→ℕ→ℕ→ℝ}
    (a:MachineState)(pc:a.pc=0)(resident:ResidentR a N b rows w M)
    (addr:a.indices 192200=base)(size:a.indices 192201=productSlotSize k q)(dim:a.indices 192204=k)(cols:a.indices 192205=q)
    (lev:a.indices 190345=h)(rank:a.indices 190521=j)(num:a.indices 191112=beta)
    (featureBase:a.indices 192300=feat)(featureQ:a.indices 192302=q)(valid:beta<q)
    (whereLive:fSlot feat k q h j+2*(w*q)≤a.indices 31)(fresh:a.indices 31≤productSlotAddress base k q h j beta)
    (F:ℕ→ℂ)(input:∀i,i<w → NLAPolynomialDegree.readComplex a.memory (fSlot feat k q h j) (i*q+beta)=F i)
    (bound:∀i,i<w → ‖F i‖≤2):
    let B:=productSlotAddress base k q h j beta
    ∃t f,execute runProductAtSlot t a=some f ∧ Halted runProductAtSlot f ∧ t≤17+productBill rows w b ∧
      f.indices 185356=B+2*q+6*w+4*rows ∧ f.indices 31=B+2*q+6*w+6*rows ∧
      (∀i,i<rows → ‖NLAPolynomialDegree.readComplex f.memory (B+2*q+6*w+4*rows) i-
        (4:ℂ)*(∑z∈Finset.range w,(⟨M false i z,M true i z⟩:ℂ)*F z)‖≤16*rowTolerance N b) ∧
      (∀z,z<B → f.memory z=a.memory z) ∧
      (∀i∈productControlPorts,i≠191110 → i≠191111 → f.indices i=a.indices i) ∧
      ∀i∈productControlReals,f.registers i=a.registers i:=by
  intro B
  obtain ⟨g,routed,hg,slot,pt,qq,mem,re,ix⟩:=route_product_slot a pc addr size dim cols lev rank num featureBase featureQ
  let g0:MachineState:={g with pc:=0}
  have frozen:∀i∈residentIndexPorts,i∉[31,192209,192208,191110,191111]:=by decide +kernel
  have installed:ResidentR g0 N b rows w M:=transport_resident_r resident (fun i hi=>ix i (frozen i hi)) (fun i _=>congrFun re i)
    (by change a.indices 31≤g.indices 31;rw [slot];exact fresh) (fun z _=>congrFun mem z)
  have bin:g0.indices 191112=beta:=(ix _ (by decide)).trans num
  have live:g0.indices 191110+2*(w*q)≤g0.indices 31:=by change g.indices 191110+_≤g.indices 31;rw [pt,slot];exact whereLive.trans fresh
  obtain ⟨u,f,ex,hf,price,ans,front,values,old⟩:=source_moment_product g0 rfl installed q beta qq bin valid live F
    (by intro i hi;change NLAPolynomialDegree.readComplex g.memory (g.indices 191110) _=_;rw [mem,pt];exact input i hi) bound
  obtain ⟨fi,fr⟩:=moment_product_controls ex
  have after:g0.indices 31=B:=slot
  rw [after] at ans front old
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ routed hg ex,halted_sequence _ _ _ hf,?_,ans,front,?_,?_,?_,?_⟩
  · change 16+1+u≤17+productBill rows w b;have mon:7*(26*b)=182*b:=by omega
    simpa only [productBill,mon] using Nat.add_le_add_left price 17
  · intro i hi;rw [←ans];exact values i hi
  · intro z hz;exact (old z hz).trans (congrFun mem z)
  · intro i hi left right
    have ok:∀i∈productControlPorts,i≠191110 → i≠191111 → i∉[31,192209,192208,191110,191111]:=by decide +kernel
    exact (fi _ hi).trans (ix _ (ok i hi left right))
  · intro i hi;exact (fr _ hi).trans (congrFun re _)
end NLARootBatch.MomentConstruction
end

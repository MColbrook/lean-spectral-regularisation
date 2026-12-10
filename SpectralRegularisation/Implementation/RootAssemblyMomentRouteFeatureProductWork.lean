module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductControlWork
public import SpectralRegularisation.Implementation.RootBatchMomentResidentTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed
open scoped BigOperators
def routeProductSlot:=sequenceProgram (program routeFeatureProduct) (program openProductSlot)
def fSlot (featureBase k q h j:ℕ):ℕ:=featureBase+2*(((h*k+j)*k)*q)
def productBill (rows w b:ℕ):ℕ:=4*(w*(182*b+37)+rows*(182*b+27)+34)+30*rows+28*w+77
theorem route_product_slot (a:MachineState)(pc:a.pc=0){k q h j beta base feat:ℕ}
    (addr:a.indices 192200=base)(size:a.indices 192201=productSlotSize k q)(dim:a.indices 192204=k)(cols:a.indices 192205=q)
    (lev:a.indices 190345=h)(rank:a.indices 190521=j)(num:a.indices 191112=beta)
    (featureBase:a.indices 192300=feat)(featureQ:a.indices 192302=q):
    ∃f,execute routeProductSlot 16 a=some f ∧ Halted routeProductSlot f ∧
      f.indices 31=productSlotAddress base k q h j beta ∧ f.indices 191110=fSlot feat k q h j ∧
      f.indices 191111=q ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i∉[31,192209,192208,191110,191111] → f.indices i=a.indices i:=by
  obtain ⟨go,hg,pt,wh,mg,rg,ix⟩:=route_feature_product a pc
  let g:=run routeFeatureProduct a
  let g0:MachineState:={g with pc:=0}
  obtain ⟨ex,hh,top,mf,rf,iy⟩:=open_product_slot g0 rfl
  have kept(i:ℕ)(hi:i∉[192209,192208,191110,191111]):g0.indices i=a.indices i:=ix i hi
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,?_,?_,?_,mf.trans mg,rf.trans rg,?_⟩
  · change (run openProductSlot g0).indices 31=_;rw [top,kept 192200 (by decide),kept 192204 (by decide),kept 192205 (by decide),kept 190345 (by decide),kept 190521 (by decide),kept 191112 (by decide),kept 192201 (by decide),addr,dim,cols,lev,rank,num,size];rfl
  · exact (iy 191110 (by decide) (by decide)).trans (by simpa only [featureBase,lev,dim,rank,featureQ,fSlot] using pt)
  · exact (iy 191111 (by decide) (by decide)).trans (wh.trans cols)
  · intro i safe;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    exact (iy i safe.1 safe.2.2.1).trans (kept i (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];tauto))
end NLARootBatch.MomentConstruction
end

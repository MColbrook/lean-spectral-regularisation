module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGatherPolePanelWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPhysicalWindowTransportWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentBumpProductColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
open scoped BigOperators
structure ProductLayout (base feat k q levels:ℕ)(a:MachineState):Prop where
  start:a.indices 192200=base
  stride:a.indices 192201=productSlotSize k q
  dim:a.indices 192204=k
  width:a.indices 192205=q
  Fstart:a.indices 192300=feat
  Fwidth:a.indices 192302=q
  endAddress:a.indices 192203=productSlabEnd base k q levels
  staticData:feat+2*((levels*k)*k*q)≤base

def slotOutput (base k q h j beta rows width:ℕ):ℕ:=productSlotAddress base k q h j beta+2*q+6*width+4*rows

structure ComputedColumns {n d:ℕ}(p floor ptr base q h count:ℕ){x:Fin (n-d)→ℂ}(j:Fin (n-d)){R:ℕ→ℕ→ℂ}
    {mem:ℕ→ℝ}{top:ℕ}(w:PublishedWindow p floor ptr top x h j R mem)(features:ℕ→ℕ→ℂ)(s:MachineState):Prop where
  values:∀beta,beta<count → ∀i,i<w.rows.length →
    ‖NLAPolynomialDegree.readComplex s.memory (slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length) i-
      (4:ℂ)*(∑z∈Finset.range w.cols.length,(⟨w.M false i z,w.M true i z⟩:ℂ)*features beta z)‖≤16*rowTolerance n (momentPackingBits n p)
  live:∀ beta,beta<count → slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length+2*w.rows.length≤s.indices 31

theorem ComputedColumns.copy {n d p floor ptr base q h count top:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{mem:ℕ→ℝ}
    {w:PublishedWindow p floor ptr top x h j R mem}{features:ℕ→ℕ→ℂ}{a f:MachineState}
    (got:ComputedColumns p floor ptr base q h count j w features a)(grow:a.indices 31≤f.indices 31)
    (old:∀z,z<a.indices 31 → f.memory z=a.memory z):ComputedColumns p floor ptr base q h count j w features f:=by
  refine ⟨?_,fun beta lt=>(got.live beta lt).trans grow⟩
  intro beta lt i hi
  have room:=got.live beta lt
  rw [show NLAPolynomialDegree.readComplex f.memory (slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length) i=
      NLAPolynomialDegree.readComplex a.memory (slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length) i by apply NLARootBatch.ReferenceTransport.pair_preserved <;>apply old <;>omega]
  exact got.values beta lt i hi
end NLARootBatch.MomentConstruction
end

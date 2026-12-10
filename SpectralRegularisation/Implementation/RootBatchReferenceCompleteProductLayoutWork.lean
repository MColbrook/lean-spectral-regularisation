module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductControlWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentAllSpatialProductsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
theorem complete_product_layout {k q base feat levels:ℕ}{side:Bool}{u f:MachineState}{t:ℕ}
    (layout:ProductLayout base feat k q levels u)(run:execute (allSpatialProducts side) t {u with pc:=0}=some f):
    ProductLayout base feat k q levels f:=by
  let ports:List ℕ:=[192200,192201,192204,192205,192300,192302,192203]
  have safe:avoidsIndexSet (allSpatialProducts side) ports.contains:=by
    cases side <;> unfold avoidsIndexSet <;> decide +kernel
  have ix(i:ℕ)(hi:i∈ports):f.indices i=u.indices i:=index_set_frame _ _ safe run (by simpa using hi)
  exact ⟨(ix _ (by decide)).trans layout.start,(ix _ (by decide)).trans layout.stride,
      (ix _ (by decide)).trans layout.dim,(ix _ (by decide)).trans layout.width,
      (ix _ (by decide)).trans layout.Fstart,(ix _ (by decide)).trans layout.Fwidth,
      (ix _ (by decide)).trans layout.endAddress,layout.staticData⟩
end NLARootBatch.MomentConstruction
end

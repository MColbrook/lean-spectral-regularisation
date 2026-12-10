module

public import SpectralRegularisation.Implementation.RootAssemblyMomentAllCellProductsWork

@[expose] public section
noncomputable section
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
theorem run_addressed_cell_products {n d p floor base feat h q levels:ℕ}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}
    (side:Bool)(j:Fin (n-d))(a:MachineState)(pc:a.pc=0)(ptr:ℕ)(address:recordOf side a=ptr)(w:PublishedWindow p floor ptr (a.indices 31) x h j R a.memory)
    (loc:ProductLayout base feat (n-d) q levels a)(hl:h<levels)(lev:a.indices 190345=h)(rank:a.indices 190521=j.val)
    (bits:a.indices 187463=momentPackingBits n p)(mesh:a.registers 187464=groupMesh (momentPackingBits n p))
    (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (live:fSlot feat (n-d) q h j.val+2*(w.cols.length*q)≤a.indices 31)
    (F:ℕ→ℕ→ℂ)(input:∀beta,beta<q → ∀i,i<w.cols.length → NLAPolynomialDegree.readComplex a.memory (fSlot feat (n-d) q h j.val) (i*q+beta)=F beta i)
    (bound:∀beta,beta<q → ∀i,i<w.cols.length → ‖F beta i‖≤2)
    (fresh:a.indices 31≤productSlotAddress base (n-d) q h j.val 0):
    ∃ t f,execute (cellProducts side) t a=some f ∧ Halted (cellProducts side) f ∧
      t≤q*(columnLoopBill (n-d) q levels base w.rows.length w.cols.length (momentPackingBits n p)+2)+3 ∧
      ProductColumnPrefix p floor ptr base q h j a w F q f:=by
  subst ptr
  exact run_cell_products side j a pc w loc hl lev rank bits mesh shift radix live F input bound fresh
end NLARootBatch.MomentConstruction
end

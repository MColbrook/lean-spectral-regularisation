module

public import SpectralRegularisation.Implementation.RootBatchMomentAllSingletonProductsWork
public import SpectralRegularisation.Implementation.RootBatchMomentSingletonRestrictedErrorWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentComputedColumnsWork
public import SpectralRegularisation.Implementation.RootBatchMomentPackedPrecisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped BigOperators
structure NearCoarsePorts (a : MachineState) (k q h first base rows cols rowPtr : ℕ) : Prop where
  dimension : a.indices 192407=k
  width : a.indices 192408=q
  level : a.indices 192400=h
  rank : a.indices 192401=first
  start : a.indices 192200=base
  stride : a.indices 192201=productSlotSize k q
  rowCount : a.indices 192403=rows
  colCount : a.indices 192402=cols
  rowList : a.indices 190480=rowPtr
theorem NearCoarsePorts.output {a : MachineState} {k q h first base rows cols rowPtr : ℕ}
    (ports : NearCoarsePorts a k q h first base rows cols rowPtr) (beta : ℕ) :
    singletonBetaProductBase a beta=slotOutput base k q h first beta rows cols := by
  simp only [singletonBetaProductBase,singletonCoarseFeatureBase,slotOutput,productSlotAddress,productSlotIndex,
    ports.dimension,ports.width,ports.level,ports.rank,ports.start,ports.stride,ports.rowCount,ports.colCount]
/-- The whole near atlas call is bound to the original measured window and
its actual cached products. F is the already produced coarse feature table. -/
theorem near_atlas_from_computed_columns {n d p floor ptr top base q h : ℕ}
    {x : Fin (n-d)→ℂ} {j : Fin (n-d)} {Rref : ℕ→ℕ→ℂ} {mem : ℕ→ℝ}
    (w : PublishedWindow p floor ptr top x h j Rref mem) (F : ℕ→ℕ→ℂ)
    (old a : MachineState) (pc : a.pc=0)
    (cached : ComputedColumns p floor ptr base q h q j w F old)
    (topOld : top≤old.indices 31) (original : ∀ z,z<top → old.memory z=mem z)
    (ports : NearCoarsePorts a (n-d) q h j.val base w.rows.length w.cols.length w.rowPtr)
    (before : old.indices 31≤a.indices 192100)
    (frozen : ∀ z,z<old.indices 31 → a.memory z=old.memory z)
    (positive : 0<a.indices 192101) (columns : singletonCoarseFeatureBase a+q≤a.indices 192101)
    (scale : a.registers 192520=8) (bounded : ∀ beta,beta<q → ∀ z:Fin w.cols.length,‖F beta z.val‖≤2) :
    ∃ t f,execute allSingletonProducts t a=some f ∧ Halted allSingletonProducts f ∧
      t≤q*(w.rows.length*(58+11*Nat.clog 2 (n-d+1))+8)+3 ∧
      SingletonBetaPrefix w.rows a q f ∧ f.indices 31=a.indices 31 ∧
      ∀ beta,beta<q → ∀ i:Fin w.rows.length,
        ‖NLAPolynomialDegree.readComplex f.memory (singletonBetaMomentAddress a beta (w.rows.get i).val) 0-
          (∑ z:Fin w.cols.length,(Matrix.conjTranspose (tailMatrix d n Rref)*tailMatrix d n Rref)
            (w.rows.get i) (w.cols.get z)*F beta z.val)‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹ := by
  have rowWords : StoredOrdinals w.rows (a.indices 190480) a.memory := by
    rw [ports.rowList]
    exact w.rowWords.transport (fun z _ hi=>(frozen z ((hi.trans_le w.packed.rowLive).trans_le topOld)).trans
      (original z (hi.trans_le w.packed.rowLive)))
  have listRoom : a.indices 190480+w.rows.length≤a.indices 192100 := by
    rw [ports.rowList];exact w.packed.rowLive.trans (topOld.trans before)
  have products (beta : ℕ) (good : beta<q) : singletonBetaProductBase a beta+2*w.rows.length≤a.indices 192100 := by
    rw [ports.output beta];exact (cached.live beta good).trans before
  obtain ⟨t,f,ex,hf,cost,result,front⟩:=write_all_singleton_products w.rows a pc
    (singleton_labels_injective w.rows w.uniqueR) positive ports.rowCount ports.width columns rowWords listRoom products
  refine ⟨t,f,ex,hf,cost,result,front,?_⟩
  intro beta good i
  let Gram : Fin (n-d)→Fin (n-d)→ℂ:=fun u v=>
    (Matrix.conjTranspose (tailMatrix d n Rref)*tailMatrix d n Rref) u v
  change ‖NLAPolynomialDegree.readComplex f.memory (singletonBetaMomentAddress a beta w.rows[i.val].val) 0-
    (∑ z:Fin w.cols.length,Gram w.rows[i.val] w.cols[z.val]*F beta z.val)‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹
  let point:=NLAPolynomialDegree.readComplex old.memory (slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length) i.val
  have sourceRead : NLAPolynomialDegree.readComplex a.memory (singletonBetaProductBase a beta) i.val=point := by
    rw [ports.output beta]
    apply NLARootBatch.ReferenceTransport.pair_preserved
    all_goals
      apply frozen
      have cap:=cached.live beta good
      have inside:=i.isLt
      omega
  have stored:=result.done beta good i
  rw [scale,sourceRead] at stored
  rw [stored]
  let M : Fin w.cols.length→ℂ:=fun z=>⟨w.M false i.val z.val,w.M true i.val z.val⟩
  have hw:=cached.values beta good i.val i.isLt
  change ‖point-(4:ℂ)*(∑ z∈Finset.range w.cols.length,
    (⟨w.M false i.val z,w.M true i.val z⟩:ℂ)*F beta z)‖≤_ at hw
  rw [←fin_sum_nat w.cols.length (fun z=>(⟨w.M false i.val z,w.M true i.val z⟩:ℂ)*F beta z)] at hw
  have algebra : (∑ z:Fin w.cols.length,((32:ℂ)*M z)*F beta z.val)/8=
      (4:ℂ)*(∑ z:Fin w.cols.length,M z*F beta z.val) := by
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    ring
  have hardware : ‖point-(∑ z:Fin w.cols.length,((32:ℂ)*M z)*F beta z.val)/8‖≤((2:ℝ)^p)⁻¹ := by
    rw [algebra]
    exact hw.trans (moment_packing_error n p (by have:=j.isLt;omega))
  have injective : Function.Injective (fun z:Fin w.cols.length=>w.cols[z.val]) := by
    intro u v same
    apply Fin.ext
    exact w.uniqueC.getElem_inj.mp same
  exact singleton_restricted_moment_error w.rows[i.val] (fun z:Fin w.cols.length=>w.cols[z.val]) injective
    (fun z=>F beta z.val) (fun z=>(32:ℂ)*M z) Gram
    point (((2:ℝ)^p)⁻¹) (by positivity) (bounded beta good) (fun z=>w.accuracy i z) hardware
#print axioms NearCoarsePorts.output
#print axioms near_atlas_from_computed_columns
end NLARootBatch.MomentConstruction
end

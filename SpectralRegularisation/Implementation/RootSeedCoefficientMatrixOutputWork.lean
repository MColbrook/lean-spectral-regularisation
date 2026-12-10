module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Returned (q R : ℕ) (initial f : MachineState) : Prop where
  count : f.indices 0=initial.indices 0
  abase : f.indices 15=initial.indices 15
  hbase : f.indices 16=initial.indices 16
  ubase : f.indices 17=initial.indices 17
  vbase : f.indices 18=initial.indices 18
  kbase : f.indices 19=initial.indices 19
  qbase : f.indices 20=initial.indices 20
  xbase : f.indices 21=initial.indices 21
  ybase : f.indices 22=initial.indices 22
  bbase : f.indices 23=initial.indices 23
  cbase : f.indices 24=initial.indices 24
  ebase : f.indices 25=initial.indices 25
  pbase : f.indices 26=initial.indices 26
  reverse : f.indices 27=reverseBase q R initial
  upper : f.indices 28=upperBase q R initial
  product : f.indices 29=productBase q R initial
  inverse : f.indices 30=inverseBase q R initial
  frontier : f.indices 31=workspaceEnd q R initial

theorem restored_values {q R : ℕ} {initial s : MachineState} (h : Allocated q R initial s) :
    Returned q R initial (run restoreAssignments s) := by
  constructor <;> simp [restoreAssignments,run,applyAssignment,destination,value,
    h.count,h.abase,h.hbase,h.ubase,h.vbase,h.kbase,h.qbase,h.xbase,h.ybase,
    h.bbase,h.cbase,h.ebase,h.pbase,h.zero,h.reverse,h.upper,h.product,h.inverse,h.frontier]

theorem Returned.indices_transfer {q R : ℕ} {initial s f : MachineState}
    (h : Returned q R initial s) (hi : f.indices=s.indices) : Returned q R initial f := by
  constructor
  · exact (congrFun hi 0).trans h.count
  · exact (congrFun hi 15).trans h.abase
  · exact (congrFun hi 16).trans h.hbase
  · exact (congrFun hi 17).trans h.ubase
  · exact (congrFun hi 18).trans h.vbase
  · exact (congrFun hi 19).trans h.kbase
  · exact (congrFun hi 20).trans h.qbase
  · exact (congrFun hi 21).trans h.xbase
  · exact (congrFun hi 22).trans h.ybase
  · exact (congrFun hi 23).trans h.bbase
  · exact (congrFun hi 24).trans h.cbase
  · exact (congrFun hi 25).trans h.ebase
  · exact (congrFun hi 26).trans h.pbase
  · exact (congrFun hi 27).trans h.reverse
  · exact (congrFun hi 28).trans h.upper
  · exact (congrFun hi 29).trans h.product
  · exact (congrFun hi 30).trans h.inverse
  · exact (congrFun hi 31).trans h.frontier

theorem InverseData.transfer {q R : ℕ} {initial s f : MachineState}
    (h : InverseData q R initial s) (hA : Allocated q R initial f)
    (hm : f.memory=s.memory) (hF : ForeignFrame s f) : InverseData q R initial f := by
  constructor
  · constructor
    · exact hA
    · simpa only [hm] using h.upper_values
    · simpa only [hm] using h.upper_unit
    · intro addr ha
      exact (congrFun hm addr).trans (h.outside addr ha)
    · exact h.foreign.trans hF
  · simpa only [hm] using h.product
  · simpa only [hm] using h.inverse_left
  · simpa only [hm] using h.inverse_right

structure Output (q R : ℕ) (initial f : MachineState)
    extends Returned q R initial f : Prop where
  data : InverseData q R initial f

end NLARootSeedCoefficientMatrixMachine
end

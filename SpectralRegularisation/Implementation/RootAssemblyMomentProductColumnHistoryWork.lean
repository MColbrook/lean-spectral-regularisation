module

public import SpectralRegularisation.Implementation.RootAssemblyMomentComputedColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
open scoped BigOperators
theorem ComputedColumns.append {n d p floor ptr base q h beta top:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{mem:ℕ→ℝ}
    {w:PublishedWindow p floor ptr top x h j R mem}{features:ℕ→ℕ→ℂ}{a f:MachineState}
    (prior:ComputedColumns p floor ptr base q h beta j w features a)(grow:a.indices 31≤f.indices 31)
    (old:∀z,z<a.indices 31 → f.memory z=a.memory z)
    (val:∀i,i<w.rows.length →
      ‖NLAPolynomialDegree.readComplex f.memory (slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length) i-
      (4:ℂ)*(∑z∈Finset.range w.cols.length,(⟨w.M false i z,w.M true i z⟩:ℂ)*features beta z)‖≤16*rowTolerance n (momentPackingBits n p))
    (live:slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length+2*w.rows.length≤f.indices 31):
    ComputedColumns p floor ptr base q h (beta+1) j w features f:=by
  have same:=prior.copy grow old
  constructor
  · intro z hz;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with earlier|rfl
    · exact same.values z earlier
    · exact val
  · intro z hz;rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with earlier|rfl
    · exact same.live z earlier
    · exact live

structure ProductColumnPrefix {n d:ℕ}(p floor ptr base q h:ℕ){x:Fin (n-d)→ℂ}(j:Fin (n-d)){R:ℕ→ℕ→ℂ}
    (entry:MachineState)(w:PublishedWindow p floor ptr (entry.indices 31) x h j R entry.memory)
    (features:ℕ→ℕ→ℂ)(beta:ℕ)(s:MachineState):Prop where
  count:s.indices 191112=beta
  total:s.indices 192205=q
  pointer:s.indices 31≤productSlotAddress base (n-d) q h j.val beta
  grown:entry.indices 31≤s.indices 31
  original:∀z,z<entry.indices 31 → s.memory z=entry.memory z
  idx:∀i∈productControlPorts,i≠191110 → i≠191111 → i≠191112 → s.indices i=entry.indices i
  reg:∀i∈productControlReals,s.registers i=entry.registers i
  done:ComputedColumns p floor ptr base q h beta j w features s

end NLARootBatch.MomentConstruction
end

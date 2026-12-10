module

public import SpectralRegularisation.Implementation.FastL1SweepDataWork
public import SpectralRegularisation.Implementation.FastL1SweepConstantsWork

@[expose] public section

/-! Immutable sweep metadata survives every actual execution, including
the charged setup literals. This exposes no extra path or clock premise. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepParams
open DeterministicSpectralRegularisation NLAFastL1SweepProgram NLAFastL1SweepData

theorem inputs_execute {n xBase outBase treeBase D : ℕ} {s final : MachineState} {ticks : ℕ}
    (h : Inputs n xBase outBase treeBase D s) (he : execute sweepProgram ticks s=some final) :
    Inputs n xBase outBase treeBase D final := by
  have hI:=(NLAFastL1SweepAudit.execution_frames s final ticks he).1
  exact {
    count:=(hI 114700 (by unfold NLAFastL1SweepAudit.KeptIndex;decide)).trans h.count
    x_base:=(hI 114701 (by unfold NLAFastL1SweepAudit.KeptIndex;decide)).trans h.x_base
    out_base:=(hI 114702 (by unfold NLAFastL1SweepAudit.KeptIndex;decide)).trans h.out_base
    insert_base:=(hI 114500 (by unfold NLAFastL1SweepAudit.KeptIndex;decide)).trans h.insert_base
    insert_limit:=(hI 114501 (by unfold NLAFastL1SweepAudit.KeptIndex;decide)).trans h.insert_limit
    query_base:=(hI 114600 (by unfold NLAFastL1SweepAudit.KeptIndex;decide)).trans h.query_base
    query_limit:=(hI 114601 (by unfold NLAFastL1SweepAudit.KeptIndex;decide)).trans h.query_limit}

theorem params_execute {n xBase outBase treeBase D : ℕ} {s final : MachineState} {ticks : ℕ}
    (h : Params n xBase outBase treeBase D s) (he : execute sweepProgram ticks s=some final) :
    Params n xBase outBase treeBase D final := by
  exact {
    inputs:=inputs_execute h.inputs he
    zero:=NLAFastL1TreePrefixConstant.execute_value sweepProgram 114710 0 ticks s final
      NLAFastL1SweepConstants.fixed_zero h.zero he
    one:=NLAFastL1TreePrefixConstant.execute_value sweepProgram 114711 1 ticks s final
      NLAFastL1SweepConstants.fixed_one h.one he
    two:=NLAFastL1TreePrefixConstant.execute_value sweepProgram 114712 2 ticks s final
      NLAFastL1SweepConstants.fixed_two h.two he
    three:=NLAFastL1TreePrefixConstant.execute_value sweepProgram 114713 3 ticks s final
      NLAFastL1SweepConstants.fixed_three h.three he
    real_zero:=NLAFastL1SweepConstants.execute_zero sweepProgram 23 ticks s final
      NLAFastL1SweepConstants.fixed_real_zero h.real_zero he}

end NLAFastL1SweepParams
end

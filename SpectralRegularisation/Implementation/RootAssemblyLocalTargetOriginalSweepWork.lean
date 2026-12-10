module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceOriginalWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCountOriginalRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.Packed
def originalTargetSweep(side:Bool):=Scan.code 190453 187515 (nextOriginalTarget side)
theorem original_target_sweep {n k r τ M s start frozen C G atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:SideQueryContext side x U cf z (τ+14) M s start frozen C G atlas a)(zero:a.indices 190453=0)
    (nodes:∀i,‖z i‖≤2)(rad:∀i,‖x i‖≤2)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (apart:∀(j:Fin n)(i:Fin k),(if side then star (z j) else z j)≠x i):
    let T:=τ+14
    let growth:=2*(T+1)+4*((T+1)*1681)+3
    ∃t f,execute (originalTargetSweep side) t a=some f ∧ Halted (originalTargetSweep side) f ∧
      t≤n*(singleTargetPrice T k M s r+5)+1 ∧
      TargetPrefix side x U cf z T M s start frozen C G atlas growth a n f ∧
      (∀j,traversalIndex side j → f.indices j=a.indices j) ∧ ∀j,traversalReal j → f.registers j=a.registers j:=by
  intro T growth
  apply count_original_rows (nextOriginalTarget side) (traversalIndex side) traversalReal a pc ctx zero
  intro j b bound state rank
  let i:Fin n:=⟨j,bound⟩
  let c:MachineState:={b with pc:=0}
  have sc:SideQueryContext side x U cf z T M s start frozen C G atlas c:=state.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨t,f,op,hf,fee,next,lo,hi,word,mem,inc,ix,re⟩:=advance_original_row c rfl sc i rank (nodes i) rad sep (apart i)
  refine ⟨t,f,bound,op,hf,fee,next,lo,?_,word,mem,inc,ix,re⟩
  change f.indices 31≤c.indices 31+growth
  dsimp only [growth,T];omega
end NLARootBatch.LocalTarget
end

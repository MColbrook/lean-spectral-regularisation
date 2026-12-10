module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllOriginalTargetsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def targetStorageAdded (n T m:ℕ):ℕ:=2*(n*m)+2*(n*m*m)+n*(2*(T+1)+4*((T+1)*1681)+3)
theorem executed_original_target_space {n k r τ M s start frozen atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (hier:QuerySource x (τ+14) start frozen a)(source:AllTargetSource side x U cf z frozen a)
    (ranks:max (a.indices 187430) (a.indices 187440)=M)(ord:a.indices 190379=s)
    (atlasPtr:a.indices (atlasBasePort side)=atlas)(stride:a.indices (atlasStridePort side)=(τ+14+1)*k*(r*s)+k+1)
    (count:a.indices (if side then 192135 else 192132)=(τ+14+1)*k*(r*s))(live:atlas+2*((τ+14+1)*k*(r*s)+k+1)^2≤a.indices 31)
    (nodes:∀i,‖z i‖≤2)(rad:∀i,‖x i‖≤2)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (apart:∀(j:Fin n)(i:Fin k),(if side then star (z j) else z j)≠x i)(u:ℕ)(f:MachineState)
    (run:execute (allOriginalTargets side) u a=some f)(halt:Halted (allOriginalTargets side) f):
    f.indices 31≤a.indices 31+targetStorageAdded n (τ+14) (queryWidth (τ+14) M s):=by
  obtain ⟨v,g,go,hg,_,_,_,_,_,_,_,hi,_,_,_⟩:=all_original_targets a pc hier source ranks ord atlasPtr stride count live nodes rad sep apart
  have eq: f=g:=(execute_halted_trace_unique _ _ _ _ _ _ run go halt hg).2
  rw [eq]
  unfold targetCBase targetGBase at hi
  unfold targetStorageAdded
  omega
end NLARootBatch.LocalTarget
end

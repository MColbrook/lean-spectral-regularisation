module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed
def gramNatPorts:List ℕ:=[132701,132810,132702,132811,132812,132813,132814]
def gramRealPorts:List ℕ:=[132730,132731,132732,132817]

/-- The same two signed fixed-point planes stay below a fixed boundary
while the row outputs and the ordinary Gram cache are written above it. -/
structure GramResident (n b cut:ℕ) (R:ℕ→ℕ→ℂ) (s:MachineState):Prop where
  active:ResidentR s n b n n (gramPlane R)
  cols:∀ p,s.indices (nextColumn p)+n≤cut
  bias:∀ p,s.indices (nextBias p)+n≤cut
  live:cut≤s.indices 31

theorem GramResident.move {n b cut:ℕ} {R:ℕ→ℕ→ℂ} {a f:MachineState} (h:GramResident n b cut R a)
    (span:cut≤f.indices 31) (mem:∀ x,x<cut → f.memory x=a.memory x)
    (nat:∀ i,i∈gramNatPorts → f.indices i=a.indices i)
    (real:∀ i,i∈gramRealPorts → f.registers i=a.registers i):GramResident n b cut R f:=by
  have cp(p:Bool):f.indices (nextColumn p)=a.indices (nextColumn p):=nat _ (by cases p <;> decide)
  have bp(p:Bool):f.indices (nextBias p)=a.indices (nextBias p):=nat _ (by cases p <;> decide)
  have cols(p):f.indices (nextColumn p)+n≤cut:=by rw [cp];exact h.cols p
  have bias(p):f.indices (nextBias p)+n≤cut:=by rw [bp];exact h.bias p
  let v:=h.active
  refine ⟨⟨(nat _ (by decide)).trans v.count,(nat _ (by decide)).trans v.height,(nat _ (by decide)).trans v.bits,
    (real _ (by decide)).trans v.mesh,(real _ (by decide)).trans v.limit,(real _ (by decide)).trans v.radix,
    (real _ (by decide)).trans v.place,v.positive,v.small,v.budget,v.bounds,fun p=>(cols p).trans span,fun p=>(bias p).trans span,?_⟩,cols,bias,span⟩
  intro p
  rw [cp,bp];exact (v.data p).transport cut (h.cols p) (h.bias p) mem
end NLARootBatch.MomentConstruction
end

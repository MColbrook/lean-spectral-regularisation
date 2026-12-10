module

public import SpectralRegularisation.Implementation.RootBatchSignAndPenaltyFromDirectoryWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramsWithSignDirectoryWork
public import SpectralRegularisation.Implementation.RootBatchLoggedReferenceAtGramOutputWork
public import SpectralRegularisation.Implementation.RootBatchOriginalBasesBelowLogWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.TriangularPreparation NLARootMixedQR NLARootBatch.FinalQ NLARootBatch.GroupDriver NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
 NLARootBatch.OccupiedGroups NLARootBatch.Log.Pack NLARootBatch.ExactHead NLARootBatch.Proxy
theorem after_static_reference_preparation {p:Parameters}{k G d prec F:ℕ}{X W:CMatrix p.n}{μ:Fin p.n→ℂ}
    {level:Fin p.n→ℕ}{R:Bool→CMatrix p.n}{a b:MachineState}
    (head:ReferenceHeadView level X W μ R d F a)(logs:LoggedReference p k G X W μ a)(below:BasesBeforeLog p.n G a)
    (grams:∀side,IntegerGramBank p.n d prec (extendR (R side)) (a.indices (mantissaPort side)) a)
    (first:b.indices 179060=a.indices 31)(next:b.indices 179061=signGroupArena (a.indices 31) p.n (groupCount (orderedLevel level)) p.n)
    (top:b.indices 31=proxyBook p.n (proxyBook p.n (signGroupArena (b.indices 179061) p.n (groupCount (orderedLevel level)) p.n)))
    (old:∀x,x<a.indices 31 → b.memory x=a.memory x)
    (saved:∀i∈signSetupSaves,b.indices i=a.indices i ∧ b.registers i=a.registers i)
    (regs:∀i,i∈[114003,114352,120002,120003,120004,178110,178111,178240,178241,180000,180012,180013,183040,183041] → b.indices i=a.indices i):
    a.indices 31≤b.indices 31 ∧ b.indices 31≤a.indices 31+18*p.n^2+8*p.n ∧
    LoggedReference p k G X W μ b ∧ BasesBeforeLog p.n G b ∧ ReferenceHeadView level X W μ R d F b ∧
    (∀side,IntegerGramBank p.n d prec (extendR (R side)) (b.indices (mantissaPort side)) b) ∧
    (∀side,a.indices 31≤b.indices (referenceSignCachePort side)):=by
  have gc:=count_le_dimension (orderedLevel level)
  have clock:b.indices 31≤a.indices 31+18*p.n^2+8*p.n:=by
    rw [top,next];unfold proxyBook signGroupArena
    have term:=Nat.mul_le_mul_left (4*p.n) gc
    nlinarith
  have up:a.indices 31≤b.indices 31:=by rw [top,next];unfold proxyBook signGroupArena;omega
  have hx(i:ℕ)(hi:i∈persistentHeadPorts):b.indices i=a.indices i:=by
    by_cases eq:i=185150
    · subst i;exact (saved _ (by decide)).1
    · apply regs
      simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  have moved:=head.move up old hx
  have oldKeys(i:ℕ)(hi:i∈oldLogPorts):b.indices i=a.indices i:=(saved i (by simp only [oldLogPorts,signSetupSaves,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega)).1
  refine ⟨up,clock,log_and_cached_source logs moved up old oldKeys (regs _ (by decide)),⟨?_,?_,?_⟩,moved,?_,?_⟩
  · rw [regs _ (by decide)];exact below.right
  · rw [regs _ (by decide)];exact below.left
  · rw [oldKeys _ (by decide)];exact below.nodes
  · intro side;rw [(saved (mantissaPort side) (by cases side <;> decide)).1];exact (grams side).copy up old
  · intro side;cases side
    · exact first.ge
    · change a.indices 31≤b.indices 179061;rw [next];unfold signGroupArena;omega
end NLARootBatch.MomentConstruction
end

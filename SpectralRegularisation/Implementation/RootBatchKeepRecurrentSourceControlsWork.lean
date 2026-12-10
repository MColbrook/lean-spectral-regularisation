module

public import SpectralRegularisation.Implementation.RootBatchRecurrentRefreshOutsideTwoArenasWork
public import SpectralRegularisation.Implementation.RootBatchReachedGroupSourceHeaderTransportWork
public import SpectralRegularisation.Implementation.RootBatchPaidRegisterListWork
public import SpectralRegularisation.Implementation.RootBatchRetainedGrowingSourceAfterInPlaceRefreshWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootBatch.Log.Pack NLARootBatch.LaneGuard
open NLARootBatch.ReferenceTransport NLARootBatch.MomentConstruction NLARootBatch.FactoredPerturbation
open NLARootBatch.ExactHead NLARootBatch.FinalQ NLARootLocalStagePotential NLAResolventTrueVectors
def groupSpatialSourceKeys:List ℕ:=[194000,194001,194002,194003,194004,194005,194006,194007,194010,194011,194012,194013,194014,194015,194016,194017,194020]
def retainedGroupKeys:List ℕ:=growingReferencePorts++[90000,106180,107700,107710,130801,131160,131161,131162,131163,131164,131165,179060,179061,
  185150,185151,186203,186230,186231,187462,187463,187464,187465,187466,187610,190302,190379]++groupSpatialSourceKeys
def retainedGroupRefresh:=protect stagedCurrentGroups retainedGroupKeys
theorem protect_recurrent_group_inputs {s b:MachineState}{t:ℕ}(pc:s.pc=0)(run:execute stagedCurrentGroups t s=some b)
    (done:Halted stagedCurrentGroups b)(stable:∀i∈staticSweepPorts,i∉[178100,181212,181213] → b.indices i=s.indices i):
    ∃f,execute retainedGroupRefresh (t+7*retainedGroupKeys.length) s=some f ∧ Halted retainedGroupRefresh f ∧
      f.memory=b.memory ∧ (∀i∈readGroupPorts,f.indices i=b.indices i) ∧
      (∀i∈factorAddressPorts++staticSweepPorts,f.indices i=b.indices i) ∧
      ∀i∈retainedGroupKeys,f.indices i=s.indices i ∧ f.registers i=s.registers i:=by
  have reset:({s with pc:=0}:MachineState)=s:=by cases s;simpa using pc.symm
  have sub(i:ℕ)(hi:i∈retainedGroupKeys):i<220000:=
    of_decide_eq_true (List.all_eq_true.mp (show retainedGroupKeys.all (fun k=>decide (k<220000))=true by decide) i hi)
  obtain ⟨f,go,hf,mem,ix,re⟩:=protect_many (s:=s) (by rwa [reset]) done retainedGroupKeys sub
  rw [reset] at go
  have check(i:ℕ)(hp:i∈readGroupPorts++(factorAddressPorts++staticSweepPorts)):f.indices i=b.indices i:=by
    have small:i<220000:=of_decide_eq_true (List.all_eq_true.mp (show (readGroupPorts++(factorAddressPorts++staticSweepPorts)).all (fun k=>decide (k<220000))=true by decide) i hp)
    rw [ix i small]
    by_cases hh:i∈retainedGroupKeys
    · rw [if_pos hh]
      have tab:((readGroupPorts++(factorAddressPorts++staticSweepPorts)).filter (fun k=>retainedGroupKeys.contains k)).all
          (fun k=>decide (k∈staticSweepPorts ∧ k∉([178100,181212,181213]:List ℕ)))=true:=by decide
      have both:=of_decide_eq_true (List.all_eq_true.mp tab i (List.mem_filter.mpr ⟨hp,by simpa using hh⟩))
      exact (stable i both.1 both.2).symm
    · simp [hh]
  exact ⟨f,go,hf,mem,fun i hi=>check i (List.mem_append.mpr (Or.inl hi)),fun i hi=>check i (List.mem_append.mpr (Or.inr hi)),
    fun i hi=>⟨(ix i (sub i hi)).trans (if_pos hi),(re i (sub i hi)).trans (if_pos hi)⟩⟩
end NLARootBatch.ReferenceStarter
end

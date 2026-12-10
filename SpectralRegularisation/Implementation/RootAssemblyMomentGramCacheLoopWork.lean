module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheColumnWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheTrailWork
public import SpectralRegularisation.Implementation.RootAssemblyQRColumnLoopCompilerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLANodewiseQuotient NLARootMixedQR

theorem gram_word_frame {x cap:ℕ} {m u:ℕ→ℝ} (frame:∀ z,z<cap → u z=m z) (hi:x+1<cap):
    complexWord u x=complexWord m x:=by
  apply Complex.ext
  · exact frame x (by omega)
  · exact frame (x+1) hi

/-- Execute the finite guard/return loop over the real dimension and current counter, retaining all older measured columns. -/
theorem run_gram_cache_columns {n b cache scratch ptr:ℕ} {R:ℕ→ℕ→ℂ} (snapshot s:MachineState)
    (pc:s.pc=0) (initial:GramTrail n b cache scratch ptr 0 R snapshot s)
    (original:ptr+2*(n*n)≤cache)
    (input:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex snapshot.memory ptr (j*n+i)=R i j)
    (bound:∀ i<n,∀ j<n,‖R i j‖≤4):
    ∃ t f,execute (columnLoop gramColumnBody) t s=some f ∧ Halted (columnLoop gramColumnBody) f ∧
      GramTrail n b cache scratch ptr n R snapshot f ∧ t≤n*(gramColumnPrice n b+2)+1:=by
  let I:=fun k s=>GramTrail n b cache scratch ptr k R snapshot s
  let C:=fun k=>k*(gramColumnPrice n b+2)
  have next (k:ℕ) (a:MachineState) (hk:k<n) (h:I k a) (pc0:a.pc=0):
      ∃ t f,execute gramColumnBody t a=some f ∧ Halted gramColumnBody f ∧ I (k+1) {f with pc:=0} ∧ C k+t+2≤C (k+1):=by
    have source(i:ℕ)(hi:i<n):NLAPolynomialDegree.readComplex a.memory ptr (k*n+i)=R i k:=by
      have before:=Nat.mul_le_mul_right n hk;rw [Nat.succ_mul] at before
      exact (gram_word_frame h.prefixMemory (x:=ptr+2*(k*n+i)) (by omega)).trans (input i hi k hk)
    obtain ⟨t,f,ex,stop,cost,res,rk,top,output,mem,high,hr⟩:=measured_gram_column a pc0 h.resident
      h.rank h.nword h.source hk original source (fun i hi=>bound i hi k hk)
    have cert:GramTrail n b cache scratch ptr (k+1) R snapshot f:=by
      refine ⟨res,rk,(high _ (by decide) (by decide)).trans h.dim,(high _ (by decide) (by decide)).trans h.nword,
        (high _ (by decide) (by decide)).trans h.source,(high _ (by decide) (by decide)).trans h.dense,
        (high _ (by decide) (by decide)).trans h.scratchWord,?_,?_,?_,?_⟩
      · rw [top,h.frontier];ring
      · intro x hx;exact (mem x (hx.trans_le h.resident.live)).trans (h.prefixMemory x hx)
      · intro j hj i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with less|eq
        · have blocks:=Nat.mul_le_mul_left (10*n) less
          rw [Nat.mul_succ] at blocks
          have addr:scratch+10*n*j+8*n+2*i+1<a.indices 31:=by rw [h.frontier];omega
          rw [gram_word_frame mem addr];exact h.previous j less i hi
        · subst j
          rw [←h.frontier];exact output i hi
      · intro i lo hi;exact ⟨(high i (by omega) (by simp;omega)).trans (h.saved i lo hi).1,
          (hr i (by omega)).trans (h.saved i lo hi).2⟩
    refine ⟨t,f,ex,stop,cert.pc 0,?_⟩
    dsimp [C];rw [Nat.succ_mul];omega
  obtain ⟨t,last,go,hh,output,time⟩:=run_column_loop gramColumnBody n I C (fun k s h=>⟨h.rank,h.dim⟩) next n 0 s (by omega) pc initial
  exact ⟨t,_,go,hh,output.pc _,by simpa [C] using time⟩
end NLARootBatch.MomentConstruction
end

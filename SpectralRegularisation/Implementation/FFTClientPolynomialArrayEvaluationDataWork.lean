module

/- Attributed source port of PolynomialArrayEvaluationDataWork; original pinned source SHA256 521003ee601f4b93a5923c43b3bdbe0172f3ac0392b0a8a6153336f24b3337c3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Ordinary coefficient rows and the exact persistent metadata for the
fixed array evaluator. No evaluation table is part of the input. -/
noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayEvaluationProgram

def Coefficients (memory : ℕ → ℝ) (base E N : ℕ) (p : ℕ → Polynomial ℂ) : Prop :=
  ∀ j < E, ∀ i < N,
    NLAPolynomialDegree.readComplex memory base (j*N+i)=(p j).coeff i

def Values (memory : ℕ → ℝ) (base completed m : ℕ) (p : ℕ → Polynomial ℂ) : Prop :=
  ∀ j < completed, ∀ i < m,
    NLAPolynomialDegree.readComplex memory base (j*m+i)=(p j).eval (i:ℂ)

structure Cached (E N m cb ob nb B j : ℕ) (s : MachineState) : Prop where
  entries : s.indices 7000=E
  coefficients : s.indices 7001=N
  samples : s.indices 7002=m
  coefficientCursor : s.indices 7003=cb+2*j*N
  outputCursor : s.indices 7004=ob+2*j*m
  nodes : s.indices 7005=nb
  arena : s.indices 7006=B
  row : s.indices 7007=j
  zero : s.indices 7009=0
  one : s.indices 7010=1
  coefficientStride : s.indices 7011=2*N
  outputStride : s.indices 7012=2*m

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cache (s : MachineState) (E N m cb ob nb B : ℕ)
    (hE : s.indices 0=E) (hN : s.indices 1=N) (hm : s.indices 2=m)
    (hcb : s.indices 15=cb) (hob : s.indices 16=ob)
    (hnb : s.indices 18=nb) (hB : s.indices 17=B) :
    Cached E N m cb ob nb B 0 (run setupAssignments s) := by
  let t := run setupAssignments s
  have eqn := NLANaturalIndexSSA.run_equations setupAssignments setup_safe s
  have keep (i : ℕ) (hi : i<7000) : t.indices i=s.indices i := by
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] 
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega
  have addEq (d l r : ℕ) (ha : Assignment.add d l r ∈ setupAssignments) :
      t.indices d=t.indices l+t.indices r := eqn (.add d l r) ha
  have hz : t.indices 7009=0 := eqn (.literal 7009 0) (by simp [setupAssignments])
  have ho : t.indices 7010=1 := eqn (.literal 7010 1) (by simp [setupAssignments])
  have he : t.indices 7000=E := by
    simpa only [value,keep 0 (by omega),hE,hz,Nat.add_zero] using
      addEq 7000 0 7009 (by simp [setupAssignments])
  have hn : t.indices 7001=N := by
    simpa only [value,keep 1 (by omega),hN,hz,Nat.add_zero] using
      addEq 7001 1 7009 (by simp [setupAssignments])
  have hs : t.indices 7002=m := by
    simpa only [value,keep 2 (by omega),hm,hz,Nat.add_zero] using
      addEq 7002 2 7009 (by simp [setupAssignments])
  refine ⟨he,hn,hs,?_,?_,?_,?_,?_,hz,ho,?_,?_⟩
  · simpa only [value,keep 15 (by omega),hcb,hz,Nat.add_zero,Nat.mul_zero,
      Nat.zero_mul] using addEq 7003 15 7009 (by simp [setupAssignments])
  · simpa only [value,keep 16 (by omega),hob,hz,Nat.add_zero,Nat.mul_zero,
      Nat.zero_mul] using addEq 7004 16 7009 (by simp [setupAssignments])
  · simpa only [value,keep 18 (by omega),hnb,hz,Nat.add_zero] using
      addEq 7005 18 7009 (by simp [setupAssignments])
  · simpa only [value,keep 17 (by omega),hB,hz,Nat.add_zero] using
      addEq 7006 17 7009 (by simp [setupAssignments])
  · exact eqn (.literal 7007 0) (by simp [setupAssignments])
  · simpa only [value,hn,two_mul] using
      addEq 7011 7001 7001 (by simp [setupAssignments])
  · simpa only [value,hs,two_mul] using
      addEq 7012 7002 7002 (by simp [setupAssignments])

theorem setup_execute_cached (k E N m cb ob nb B : ℕ) (s : MachineState)
    (hpc : s.pc=address k 0) (hE : s.indices 0=E) (hN : s.indices 1=N)
    (hm : s.indices 2=m) (hcb : s.indices 15=cb) (hob : s.indices 16=ob)
    (hnb : s.indices 18=nb) (hB : s.indices 17=B) :
    ∃ t, execute (arrayProgram k) 13 s=some t ∧ t.pc=address k 1 ∧
      Cached E N m cb ob nb B 0 t ∧ t.memory=s.memory ∧
      t.registers=s.registers ∧ (∀ i, 7020 ≤ i → t.indices i=s.indices i) := by
  let u := run setupAssignments {s with pc:=0}
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments {s with pc:=0} rfl
  have h := execute_call k 0 1 (NLANaturalIndexCode.program setupAssignments)
    (by decide) rfl s u hpc setupAssignments.length he hh
  refine ⟨callResult k 0 1 u,by simpa [setupAssignments] using h,rfl,?_,?_,?_,?_⟩
  · rcases setup_cache {s with pc:=0} E N m cb ob nb B hE hN hm hcb hob hnb hB with
      ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
    exact ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
  · exact run_memory setupAssignments {s with pc:=0}
  · exact run_reals setupAssignments {s with pc:=0}
  · intro i hi
    change (run setupAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega

theorem readComplex_row (memory : ℕ → ℝ) (base j N i : ℕ) :
    NLAPolynomialDegree.readComplex memory (base+2*j*N) i=
      NLAPolynomialDegree.readComplex memory base (j*N+i) := by
  have he : base+2*j*N+2*i=base+2*(j*N+i) := by ring
  simp only [NLAPolynomialDegree.readComplex,he]

theorem coefficients_row (memory : ℕ → ℝ) (base E N j : ℕ)
    (p : ℕ → Polynomial ℂ) (hc : Coefficients memory base E N p) (hj : j<E) :
    ∀ i < N, NLAPolynomialDegree.readComplex memory (base+2*j*N) i=(p j).coeff i := by
  intro i hi
  rw [readComplex_row]
  exact hc j hj i hi

theorem copied_row_values (source destination initial : ℕ → ℝ)
    (sourceBase outputBase j m : ℕ) (p : Polynomial ℂ)
    (hcopy : ∀ z < 2*m,
      destination (outputBase+2*j*m+z)=source (sourceBase+z))
    (hvalues : ∀ i < m, NLAPolynomialDegree.readComplex source sourceBase i=p.eval (i:ℂ)) :
    ∀ i < m,
      NLAPolynomialDegree.readComplex destination outputBase (j*m+i)=p.eval (i:ℂ) := by
  intro i hi
  rw [←hvalues i hi,←readComplex_row]
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex,Complex.re,Complex.im]
  · exact hcopy (2*i) (by omega)
  · simpa only [Nat.add_assoc] using hcopy (2*i+1) (by omega)

end NLAFFTClientPolynomialArrayEvaluationData

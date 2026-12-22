module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd36CliqueContactBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u

private def Orders (k : Nat) : Prop :=
  ∀ a b : Fin 4,a≠b→∃ f : Fin (k+1)→Fin 4,
    Function.Injective f ∧ f 0=a ∧ f (Fin.last k)=b

private theorem orders (k : Nat) (lo : 1≤k) (hi : k≤3) : Orders k := by
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl <;> unfold Orders <;> decide +kernel

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin 4→V) (outside : ∀ i j,P.vertex i≠W j)
    (clique : ∀ a b,a≠b → G.Adj (W a) (W b)) (absent : ¬Extends P) (long : 12≤p) :
    fourSum (fun r=>contacts P (W r))≤p+3 := by
  classical
  have once : Function.Injective W := by
    intro a b eq
    by_contra! ne
    exact G.irrefl (eq ▸ clique a b ne)
  have noClose (i j : Fin (p+1)) (left : i.val<j.val) (right : j.val ≤ i.val+4) (a b : Fin 4)
      (different : a≠b) (first : G.Adj (W a) (P.vertex i)) (last : G.Adj (W b) (P.vertex j)) : False := by
    let k := max 1 (j.val-i.val-1)
    have klo : 1≤k := by dsimp only [k];omega
    have khi : k≤3 := by dsimp only [k];omega
    obtain ⟨f,injective,start,finish⟩ := orders k klo khi a b different
    let Q : Path G.Adj (k+1) :=
      ⟨W∘f,once.comp injective,fun t=>clique _ _ (fun eq=>by
        have hits := congrArg Fin.val (injective eq)
        change t.val=t.val+1 at hits
        omega)⟩
    apply absent
    apply bridge_detour P Q (fun u v=>outside u (f v)) i j left
      (by dsimp only [k];omega) (by dsimp only [k];omega)
    · change G.Adj (P.vertex i) (W (f 0))
      rw [start]
      exact first.symm
    change G.Adj (W (f (Fin.last k))) (P.vertex j)
    rwa [finish]
  have consecutive (i j : Fin (p+1)) (next : i.val+1=j.val) (a b : Fin 4)
      (first : G.Adj (W a) (P.vertex i)) (last : G.Adj (W b) (P.vertex j)) : False := by
    by_cases same : a=b
    · subst b
      exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P (W a)
        (fun k=>outside k a) i j next first last)
    exact noClose i j (by omega) (by omega) a b same first last
  let D := (Finset.univ : Finset (Fin 4×Fin (p+1))).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  let buckets := (p+5)/5
  let group (u : Fin 4×Fin (p+1)) : Fin buckets := ⟨u.2.val/5,by
    dsimp only [buckets]
    have := u.2.isLt
    omega⟩
  let inGroup (g : Fin buckets) := D.filter (fun u=>group u=g)
  have adjacency {g : Fin buckets} {u : Fin 4×Fin (p+1)} (member : u∈inGroup g) :
      G.Adj (W u.1) (P.vertex u.2) := (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
  have inside {g : Fin buckets} {u : Fin 4×Fin (p+1)} (member : u∈inGroup g) :
      u.2.val/5=g.val := congrArg Fin.val (Finset.mem_filter.mp member).2
  have span {g : Fin buckets} {a b : Fin 4×Fin (p+1)}
      (ha : a∈inGroup g) (hb : b∈inGroup g) : a.2.val ≤ b.2.val+4 := by
    have ga := inside ha
    have gb := inside hb
    omega
  have fibre (g : Fin buckets) : (inGroup g).card≤4 := by
    by_cases thick : ∃ a b : Fin 4×Fin (p+1),a∈inGroup g ∧ b∈inGroup g ∧ a.2=b.2 ∧ a.1≠b.1
    · obtain ⟨a,b,ha,hb,together,different⟩ := thick
      have same (u : Fin 4×Fin (p+1)) (hu : u∈inGroup g) : u.2=a.2 := by
        by_contra! neq
        have differentIndices : u.2.val≠a.2.val := fun eq=>neq (Fin.ext eq)
        by_cases early : u.2.val<a.2.val
        · by_cases alt : u.1=a.1
          · exact noClose u.2 b.2 (by rw [←together];omega) (span hb hu)
                u.1 b.1 (fun eq=>different (alt.symm.trans eq)) (adjacency hu) (adjacency hb)
          exact noClose u.2 a.2 early (span ha hu) u.1 a.1 alt (adjacency hu) (adjacency ha)
        by_cases alt : u.1=a.1
        · exact noClose b.2 u.2 (by rw [←together];omega) (span hu hb)
              b.1 u.1 (fun eq=>different (alt.symm.trans eq.symm)) (adjacency hb) (adjacency hu)
        exact noClose a.2 u.2 (by omega) (span hu ha) a.1 u.1 (Ne.symm alt) (adjacency ha) (adjacency hu)
      have injective : Function.Injective (fun u : {u // u∈inGroup g}=>u.val.1) := by
        intro a b eq
        exact Subtype.ext (Prod.ext eq ((same a.val a.property).trans (same b.val b.property).symm))
      simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ injective
    have thin (a b : Fin 4×Fin (p+1)) (ha : a∈inGroup g) (hb : b∈inGroup g) (same : a.2=b.2) : a=b := by
      apply Prod.ext _ same
      by_contra! neq
      exact thick ⟨a,b,ha,hb,same,neq⟩
    let index (u : Fin 4×Fin (p+1)) : Fin 5 := ⟨u.2.val%5,Nat.mod_lt _ (by decide)⟩
    have miss : ∃ k : Fin 5, ∀ a∈inGroup g,index a≠k := by
      by_contra! full
      obtain ⟨a,ha,aZero⟩ := full 0
      obtain ⟨b,hb,bOne⟩ := full 1
      have i0 : a.2.val%5=0 := congrArg Fin.val aZero
      have i1 : b.2.val%5=1 := congrArg Fin.val bOne
      have ga := inside ha
      have gb := inside hb
      exact consecutive a.2 b.2 (by omega) a.1 b.1 (adjacency ha) (adjacency hb)
    obtain ⟨k,excludes⟩ := miss
    let encode (u : {u // u∈inGroup g}) : {r // r∈(Finset.univ : Finset (Fin 5)).erase k} :=
      ⟨index u.val,Finset.mem_erase.mpr ⟨excludes _ u.property,Finset.mem_univ _⟩⟩
    have injective : Function.Injective encode := by
      intro a b eq
      have digits : a.val.2.val%5=b.val.2.val%5 :=
        congrArg (fun r => r.val.val) eq
      have ga := inside a.property
      have gb := inside b.property
      exact Subtype.ext (thin _ _ a.property b.property (Fin.ext (by omega)))
    have count := Fintype.card_le_of_injective encode injective
    rw [Fintype.card_coe,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin] at count
    exact count
  have count : D.card≤4*buckets := by
    have partition : D.card=∑ g : Fin buckets,(inGroup g).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [partition]
    calc
      _≤∑ _ : Fin buckets,4 := Finset.sum_le_sum (fun g _=>fibre g)
      _=4*buckets := by simp [Nat.mul_comm]
  have countExact : D.card=familyContacts P W := (Fintype.card_subtype _).symm
  rw [countExact,(fanFact% Erdos556External.TwoPathExtension.familyContacts_eq)] at count
  dsimp only [buckets] at count
  omega

#print axioms bound
end Erdos556External.Odd36CliqueContactBudget

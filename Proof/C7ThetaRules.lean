module
import all C7ThetaTrace
namespace Erdos556External.C7ThetaRules
open RamseyC9 ExteriorBlockReduction C7ThetaTrace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
variable {n p q m w δ r : Nat} {G : Graph n}

structure Floor (G : Graph n) (δ : Nat) : Prop where
  stock : 6≤δ
  small : n≤3*δ+4
  minimum : ∀ x,δ≤load G x
  absent : ¬ContainsExact G 7

def Unique (p : Nat) (v : Nat→Fin n) : Prop :=
  ∀ i j,i<p→j<p→v i=v j→i=j

def Avoid (G : Graph n) (p m : Nat) : Prop :=
  ∀ v : Nat→Fin n,Unique p v→Sound G v p m→False

theorem direct (bd : Floor G δ) (code : Nat) (test : valid p m p code=true) : Avoid G p m :=
  fun _ inj good=>contradiction bd.absent inj good test

def MapTest (p m q w c : Nat) : Prop :=
  (∀ a : Fin q,digit c a.val<p) ∧
  (∀ a b : Fin q,digit c a.val=digit c b.val → a=b) ∧
  (∀ a b : Fin q,arc w a.val b.val=true → arc m (digit c a.val) (digit c b.val)=true)

instance (p m q w c : Nat) : Decidable (MapTest p m q w c) := by
  unfold MapTest
  infer_instance

theorem sub (bad : Avoid G q w) (c : Nat) (test : MapTest p m q w c) : Avoid G p m := by
  intro v inj good
  apply bad (fun a=>v (digit c a))
  · intro i j hi hj h
    exact congrArg Fin.val (test.2.1 ⟨i,hi⟩ ⟨j,hj⟩ (inj _ _ (test.1 ⟨i,hi⟩) (test.1 ⟨j,hj⟩) h))
  intro i j hi hj h
  exact good _ _ (test.1 ⟨i,hi⟩) (test.1 ⟨j,hj⟩) (test.2.2 ⟨i,hi⟩ ⟨j,hj⟩ h)

def Clear (p m : Nat) : Prop :=
  ∀ i : Fin (p+1),arc m p i.val=false ∧ arc m i.val p=false

instance (p m : Nat) : Decidable (Clear p m) := by
  unfold Clear
  infer_instance

theorem covered (high : p<18) (low : r<p) (ok : Clear p m)
    (more : Avoid G (p+1) (m ||| pair r p)) (v : Nat→Fin n)
    (inj : Unique p v) (good : Sound G v p m) :
    ∀ x,G.Adj (v r) x→∃ j : Fin p, v j.val=x := by
  intro x edge
  by_contra miss
  let u (i : Nat) := if i<p then v i else x
  apply more u
  · intro i j hi hj e
    unfold u at e
    split_ifs at e with a b b
    · exact inj i j a b e
    · exact (miss ⟨⟨i,a⟩,e⟩).elim
    · exact (miss ⟨⟨j,b⟩,e.symm⟩).elim
    omega
  have prev : Sound G u (p+1) m := by
    intro i j hi hj e
    have si : i<p := by
      by_contra h
      rw [show i=p by omega] at e
      exact Bool.noConfusion ((ok ⟨j,hj⟩).1.symm.trans e)
    have sj : j<p := by
      by_contra h
      rw [show j=p by omega] at e
      exact Bool.noConfusion ((ok ⟨i,hi⟩).2.symm.trans e)
    simpa only [u,if_pos si,if_pos sj] using good i j si sj e
  exact add prev high (by omega) (by omega) (by simpa [u,low] using edge)

theorem internal (bd : Floor G δ) (high : p<18) (low : r<p) (ok : Clear p m)
    (more : Avoid G (p+1) (m ||| pair r p)) (v : Nat→Fin n)
    (inj : Unique p v) (good : Sound G v p m) :
    let C := Finset.univ.filter (fun j : Fin p=>G.Adj (v r) (v j.val))
    6≤C.card := by
  classical
  let C := Finset.univ.filter (fun j : Fin p=>G.Adj (v r) (v j.val))
  let D := {x : Fin n // G.Adj (v r) x}
  have select (x : D) : ∃ j : C, v j.val.val=x.val := by
    obtain ⟨j,e⟩ := covered high low ok more v inj good x.val x.property
    exact ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ x.property⟩⟩,e⟩
  choose send eq using select
  have once : Function.Injective send := by
    intro x y a
    apply Subtype.ext
    rw [←eq x,←eq y,a]
  have limit := Fintype.card_le_of_injective send once
  rw [Fintype.card_coe] at limit
  exact le_trans (le_trans bd.stock (bd.minimum _)) limit

theorem grow (bd : Floor G δ) (r : Nat) (high : p<18) (low : r<p) (ok : Clear p m)
    (more : Avoid G (p+1) (m ||| pair r p)) (L : Finset (Fin p)) (tiny : L.card≤5)
    (valid : ∀ j : Fin p, j∉L→j.val≠r→Avoid G p (m ||| pair r j.val)) : Avoid G p m := by
  intro v inj good
  have h := internal bd high low ok more v inj good
  have bound : (Finset.univ.filter (fun j : Fin p=>G.Adj (v r) (v j.val))) ⊆ L := by
    intro j hj
    have link := (Finset.mem_filter.mp hj).2
    have diff : j.val≠r := by
      intro eq
      rw [eq] at link
      exact G.loopless _ link
    by_contra away
    exact valid j away diff v inj (add good (by omega) (by omega) (by omega) link)
  exact (by have := Finset.card_le_card bound; dsimp only at h; omega)

theorem force (bd : Floor G δ) (r : Nat) (low : r<7) (ok : Clear 7 m)
    (more : Avoid G 8 (m ||| pair r 7)) (w : Nat)
    (new : ∀ i j : Fin 7,arc w i.val j.val=true →
      arc m i.val j.val=true ∨ (i.val=r ∨ j.val=r) ∧ i≠j)
    (bad : Avoid G 7 w) : Avoid G 7 m := by
  intro v inj good
  have h := internal bd (by decide) low ok more v inj good
  let C := Finset.univ.filter (fun j : Fin 7=>G.Adj (v r) (v j.val))
  let S := Finset.univ.erase (⟨r,low⟩ : Fin 7)
  have subC : C ⊆ S := by
    intro j hj
    have link := (Finset.mem_filter.mp hj).2
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact G.loopless _ link
  have amount : S.card=6 := by simp [S]
  have eq : S=C := (Finset.eq_of_subset_of_card_le subC (by rw [amount]; exact h)).symm
  have full (j : Fin 7) (diff : j.val≠r) : G.Adj (v r) (v j.val) := by
    have mem : j∈S := Finset.mem_erase.mpr ⟨fun e=>diff (congrArg Fin.val e),Finset.mem_univ _⟩
    rw [eq] at mem
    exact (Finset.mem_filter.mp mem).2
  apply bad v inj
  intro i j hi hj e
  rcases new ⟨i,hi⟩ ⟨j,hj⟩ e with old|⟨same|same,neq⟩
  · exact good i j hi hj old
  · change i=r at same
    subst i
    exact full ⟨j,hj⟩ (fun e=>neq (Fin.ext e.symm))
  change j=r at same
  subst j
  exact G.symmetric (full ⟨i,hi⟩ (fun e=>neq (Fin.ext e)))

#print axioms force
#print axioms grow
end Erdos556External.C7ThetaRules

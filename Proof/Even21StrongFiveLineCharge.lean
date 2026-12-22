module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Even21StrongFiveLineCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private def pair (i j : Fin 5) : Fin 5×Fin 5 := if i<j then (i,j) else (j,i)

private theorem pair_sum (i j : Fin 5) : (pair i j).1.val+(pair i j).2.val=i.val+j.val := by
  unfold pair
  split_ifs <;> simp [Nat.add_comm]

private theorem pair_lt (i j : Fin 5) (different : i≠j) : (pair i j).1<(pair i j).2 := by
  unfold pair
  split_ifs with same
  · exact same
  exact lt_of_le_of_ne (le_of_not_gt same) different.symm

theorem score {Z : Type u} [Fintype Z] (line : Fin 5→Z→Prop)
    (noRepeat : ∀ (i j : Fin 5), i<j → ∀ z w : Z,
      line i z → line j z → line i w → line j w → z=w) :
    (∑ i : Fin 5,Fintype.card {z : Z // line i z})≤Fintype.card Z+10 := by
  classical
  let key (z : Z) : Fin 5 := if h : ∃ i,line i z then Classical.choose h else 0
  have chosen (i : Fin 5) (z : Z) (hit : line i z) : line (key z) z := by
    have present : ∃ j,line j z := ⟨i,hit⟩
    change line (if h : ∃ j,line j z then Classical.choose h else 0) z
    rw [dite_eq_left present]
    exact Classical.choose_spec present
  have both (i j : Fin 5) (z : Z) (a : line i z) (b : line j z) :
      line (pair i j).1 z ∧ line (pair i j).2 z := by
    unfold pair
    split_ifs
    · exact ⟨a,b⟩
    exact ⟨b,a⟩
  let project (x : Σ i : Fin 5,{z : Z // line i z}) : Z ⊕ {a : Fin 5×Fin 5 // a.1<a.2} :=
    if same : x.1=key x.2.val then Sum.inl x.2.val
    else Sum.inr ⟨pair x.1 (key x.2.val),pair_lt _ _ same⟩
  have injective : Function.Injective project := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    by_cases ix : i=key x.val
    · by_cases jy : j=key y.val
      · simp only [project,ix,jy,dite_eq_left,Sum.inl.injEq] at eq
        have same := ix.trans ((congrArg key eq).trans jy.symm)
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext eq)
      simp [project,ix,jy] at eq
    by_cases jy : j=key y.val
    · simp [project,ix,jy] at eq
    have tags :
        (⟨pair i (key x.val),pair_lt _ _ ix⟩ : {a : Fin 5×Fin 5 // a.1<a.2}) =
          ⟨pair j (key y.val),pair_lt _ _ jy⟩ := by
      simpa only [project,dite_eq_right ix,dite_eq_right jy,Sum.inr.injEq] using eq
    have pairEq : pair i (key x.val)=pair j (key y.val) := congrArg Subtype.val tags
    have linksX := both i (key x.val) x.val x.property (chosen _ _ x.property)
    have linksY := both j (key y.val) y.val y.property (chosen _ _ y.property)
    rw [←pairEq] at linksY
    have same : x.val=y.val := noRepeat _ _ (pair_lt _ _ ix)
      x.val y.val linksX.1 linksX.2 linksY.1 linksY.2
    have compare := congrArg (fun ij : Fin 5×Fin 5=>ij.1.val+ij.2.val) pairEq
    rw [pair_sum,pair_sum,same] at compare
    have ij : i=j := Fin.ext (by omega)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext same)
  have bound := Fintype.card_le_of_injective project injective
  have cnt : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2}=10 := by decide +kernel
  simpa only [Fintype.card_sigma,Fintype.card_sum,cnt] using bound

theorem impossible {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (stock : 32≤δ)
    (length : q≤6) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P)
    (rows : Fin 5→Fin (q+1)) (distinct : Function.Injective rows)
    (noRepeat : ∀ i j : Fin 5,i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex (rows i)) z.val.val → G.Adj (Q.vertex (rows j)) z.val.val →
      G.Adj (Q.vertex (rows i)) w.val.val → G.Adj (Q.vertex (rows j)) w.val.val → z=w) :
    False := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin (q+1)) := contacts P (Q.vertex i)
  let v (i : Fin (q+1)) := contacts Q (Q.vertex i)
  let line (i : Fin 5) (z : Z) := G.Adj (Q.vertex (rows i)) z.val.val
  let deg (i : Fin 5) := Fintype.card {z : Z // line i z}
  have outer := score line noRepeat
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have all := contacts_total G P Q apart standard
  change (∑ i,u i)≤p+q+1 at all
  have onP : (∑ i : Fin 5,u (rows i))≤p+q+1 := by
    rw [←Finset.sum_image distinct.injOn]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans all
  have onQ : (∑ i : Fin 5,v (rows i))≤5*q := by
    have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q (rows i))
    simpa using total
  have one (i : Fin 5) : δ≤u (rows i)+v (rows i)+deg i := by
    let x : Outside P := ⟨Q.vertex (rows i),fun j=>apart j (rows i)⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  change (∑ i,deg i)≤Fintype.card Z+10 at outer
  omega

#print axioms impossible
end Erdos556External.Even21StrongFiveLineCharge

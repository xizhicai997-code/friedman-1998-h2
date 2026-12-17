import ReplayProof
import Meta
set_option autoImplicit false
namespace Catalog
open Fast Friedman

private theorem notMemOfContainsFalse {B : List Nat} {k : Nat} (h : B.contains k = false) :
    k ∉ B := by
  intro hb
  have hc : B.contains k = true := List.contains_iff_exists_mem_beq.mpr ⟨k, hb, beq_self_eq_true k⟩
  rw [hc] at h
  contradiction

private theorem apartSound {A B : Sizes} (h : apart A B = true) : ApartSizes A B := by
  intro k hk hb
  have h1 := List.all_eq_true.mp h k hk
  simp only [Bool.not_eq_true'] at h1
  exact notMemOfContainsFalse h1 hb

private theorem smallCertified :
    (List.range 92).all (fun i => certified (i + 1)) = true := by decide +kernel

private theorem certOfSmall {a : Nat} (hp : 0 < a) (hle : a ≤ 92) : certified a = true := by
  have h := List.all_eq_true.mp smallCertified (a - 1) (List.mem_range.mpr (by omega))
  simpa [show a - 1 + 1 = a by omega] using h

private theorem foldrMulAppend (fa fb : List Nat) :
    (fa ++ fb).foldr Nat.mul 1 = fa.foldr Nat.mul 1 * fb.foldr Nat.mul 1 := by
  induction fa with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    exact (Nat.mul_assoc x _ _).symm

private theorem prodMul {a b : Nat} (ha : ProductOK a) (hb : ProductOK b) : ProductOK (a * b) := by
  obtain ⟨fa, rfl, ca⟩ := ha
  obtain ⟨fb, rfl, cb⟩ := hb
  refine ⟨fa ++ fb, foldrMulAppend fa fb, ?_⟩
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact ca f h1
  · exact cb f h2

private theorem smallProdOK {fs : List Nat} (h : small fs = true) : ProductOK (prod fs) := by
  refine ⟨fs, rfl, ?_⟩
  intro f hf
  have e := List.all_eq_true.mp h f hf
  obtain ⟨hp, hle⟩ := of_decide_eq_true e
  exact certOfSmall hp hle

private theorem smallFilter {fs : List Nat} (p : Nat → Bool) (h : small fs = true) :
    small (fs.filter p) = true := by
  apply List.all_eq_true.mpr
  intro f hf
  exact List.all_eq_true.mp h f (List.mem_filter.mp hf).1

private def allHeightsCheck : Bool :=
  (List.range Data.heights.size).all fun a =>
    let m := lookup Data.heights a 0
    m == 0 || Friedman.Test.tableCheck a m

private theorem allHeightsTrue : allHeightsCheck = true := by native_decide

private theorem heightsOK {a : Nat} (hp : 0 < lookup Data.heights a 0) :
    HeightTable a (lookup Data.heights a 0) := by
  have hlt : a < Data.heights.size :=
    Nat.lt_of_not_ge fun hge => by
      have hzero : lookup Data.heights a 0 = 0 := by
        unfold lookup
        simp [Nat.not_lt.mpr hge]
      omega
  have h := List.all_eq_true.mp allHeightsTrue a (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hz | hok
  · omega
  · exact Friedman.Test.tableOK hok

private theorem leafSound {w a d : Nat} (hd : ProductOK d)
    (hok : (leaf Data.heights w a d).ok = true) :
    RowCode w a d (leaf Data.heights w a d).cap (leaf Data.heights w a d).sizes := by
  unfold leaf at hok ⊢
  dsimp only at hok ⊢
  obtain ⟨hw, pa, pd, cop, ph⟩ := of_decide_eq_true hok
  refine RowCode.leaf hw pa pd cop hd (heightsOK ph) ?_
  intro t pt lt
  exact List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by rw [show t - 1 + 1 = t by omega]⟩

private theorem makeRowsSound {w d a : Nat} {as : List Nat}
    (hd : ProductOK d) (hs : small (a :: as) = true)
    (hok : (makeRows Data.heights w d a as).ok = true) :
    RowCode w (prod (a :: as)) d (makeRows Data.heights w d a as).cap
      (makeRows Data.heights w d a as).sizes := by
  induction as generalizing d a with
  | nil =>
    have hprod : prod [a] = a := Nat.mul_one a
    rw [hprod]
    exact leafSound hd hok
  | cons b bs ih =>
    simp only [makeRows, join] at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨cop, hu⟩, hv⟩, hap⟩ := hok
    have hsplit : decide (0 < a ∧ a ≤ 92) = true ∧ small (b :: bs) = true := by
      unfold small at hs ⊢
      exact Bool.and_eq_true_iff.mp (by simpa [List.all_cons] using hs)
    obtain ⟨hpa, hlea⟩ := of_decide_eq_true hsplit.1
    have hk : ProductOK (prod (b :: bs)) := smallProdOK hsplit.2
    have ha : ProductOK a := ⟨[a], Nat.mul_one a, fun f hf => by
      simp only [List.mem_singleton] at hf
      subst hf
      exact certOfSmall hpa hlea⟩
    have rx := leafSound (prodMul hk hd) hu
    have ry := ih (prodMul ha hd) hsplit.2 hv
    change RowCode w (a * prod (b :: bs)) d _ _
    exact RowCode.join cop rx ry (apartSound hap)

private theorem reservesLookup {i : Nat} (hlt : i < Data.reserves.size) :
    let r := lookup Data.reserves i (0, 0, [])
    ∃ ts : List Tile, ((r.1, r.2.1), ts) ∈ spares ∧ r.2.2 = ts.map Tile.s := by
  have hlen : i < spares.length := by
    simpa [Data.reserves] using hlt
  have heq : lookup Data.reserves i (0, 0, []) =
      ((spares[i]'hlen).1.1, (spares[i]'hlen).1.2, (spares[i]'hlen).2.map Tile.s) := by
    unfold lookup
    rw [dif_pos hlt]
    simp [Data.reserves]
  rw [heq]
  refine ⟨(spares[i]'hlen).2, ?_, rfl⟩
  exact List.getElem_mem hlen

private theorem makeSparesSound {fs : List Nat} {w : Nat} {ids : List Nat}
    (hs : small fs = true)
    (hok : (makeSpares Data.reserves fs w ids).ok = true) :
    ReserveCode w ids.length (makeSpares Data.reserves fs w ids).sizes := by
  induction ids with
  | nil => exact ReserveCode.zero
  | cons i is ih =>
    simp only [makeSpares, attach] at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hold, hw, hd, hu⟩, hap⟩ := hok
    have hlt : i < Data.reserves.size :=
      Nat.lt_of_not_ge fun hge => by
        have hzero : lookup Data.reserves i (0, 0, []) = (0, 0, []) := by
          unfold lookup
          simp [Nat.not_lt.mpr hge]
        rw [hzero] at hu
        omega
    obtain ⟨ts, hmem, hmap⟩ := reservesLookup hlt
    have hprev := ih hold
    have hclean : ProductOK (prod (other fs (lookup Data.reserves i (0, 0, [])).1
        (lookup Data.reserves i (0, 0, [])).2.1)) :=
      smallProdOK (smallFilter _ hs)
    have hupper : ∀ t ∈ ts, prod (other fs (lookup Data.reserves i (0, 0, [])).1
        (lookup Data.reserves i (0, 0, [])).2.1) * t.s ∈
        (lookup Data.reserves i (0, 0, [])).2.2.map
          (prod (other fs (lookup Data.reserves i (0, 0, [])).1
            (lookup Data.reserves i (0, 0, [])).2.1) * ·) := by
      intro t ht
      rw [hmap]
      exact List.mem_map.mpr ⟨t.s, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩
    exact ReserveCode.add hprev hw hd hclean hmem hupper (apartSound hap)

private theorem assembleSound {lo hi a : Nat} {as ids : List Nat}
    (hok : (assemble Data.heights Data.reserves lo hi a as ids).ok = true) :
    StripCode lo hi (assemble Data.heights Data.reserves lo hi a as ids).w
      (assemble Data.heights Data.reserves lo hi a as ids).sizes := by
  unfold assemble at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨hs, hr⟩, hb⟩, ⟨⟨⟨hw, hlt, hcap, hm⟩, hap⟩, hnw⟩, hnb⟩ := hok
  have hone : ProductOK 1 := ⟨[], rfl, by simp⟩
  have hrow := makeRowsSound hone hs hr
  have hsp := makeSparesSound hs hb
  have hpw := smallProdOK hs
  exact ⟨_, _, _, _, hrow, hsp, hw, hlt, hcap, hm, hpw, apartSound hap,
    notMemOfContainsFalse hnw, notMemOfContainsFalse hnb, rfl⟩

private theorem descSound {lo hi : Nat} {s : String}
    (hok : (desc Data.heights Data.reserves lo hi s).ok = true) :
    StripCode lo hi (desc Data.heights Data.reserves lo hi s).w
      (desc Data.heights Data.reserves lo hi s).sizes := by
  unfold desc at hok ⊢
  split at hok
  · split at hok
    · simp [failed] at hok
    · exact assembleSound hok
  · simp [failed] at hok

private theorem entryStripSound {lo hi : Nat} {recipes : String} {i : Nat}
    (hok : (entry (catalog Data.heights Data.reserves lo hi recipes) i).ok = true) :
    StripCode lo hi (entry (catalog Data.heights Data.reserves lo hi recipes) i).w
      (entry (catalog Data.heights Data.reserves lo hi recipes) i).sizes := by
  unfold entry lookup at hok ⊢
  split at hok
  · rename_i hlt
    rw [dif_pos hlt]
    cases i with
    | zero =>
      simp [catalog, failed] at hok
    | succ k =>
      have hk : k < (recipes.splitOn "|").length := by
        simpa [catalog] using hlt
      have heq : (catalog Data.heights Data.reserves lo hi recipes)[k + 1]'hlt =
          desc Data.heights Data.reserves lo hi ((recipes.splitOn "|")[k]'hk) := by
        simp [catalog]
      rw [heq] at hok ⊢
      exact descSound hok
  · simp [failed] at hok

private theorem insertSize (a : Owners) (s i : Nat) :
    (insert a s i).size = a.size := by
  unfold insert
  exact Array.size_modify

private theorem insertMemOld {a : Owners} (hsz : a.size = 1048576) {s i s' j : Nat}
    (hm : (s', j) ∈ owner a s') : (s', j) ∈ owner (insert a s i) s' := by
  unfold owner lookup insert at *
  have hk' : key s' < a.size := by rw [hsz]; exact Nat.mod_lt s' (by decide)
  have hsz' : (a.modify (key s) (fun xs => (s, i) :: xs)).size = a.size := Array.size_modify
  have hk'' : key s' < (a.modify (key s) (fun xs => (s, i) :: xs)).size := by rw [hsz']; exact hk'
  rw [dif_pos hk'] at hm
  rw [dif_pos hk'']
  by_cases he : key s = key s'
  · simp only [he, Array.getElem_modify_self]
    exact List.mem_cons_of_mem _ hm
  · rw [Array.getElem_modify_of_ne (by omega)]
    exact hm

private theorem insertMemNew {a : Owners} (hsz : a.size = 1048576) (s i : Nat) :
    (s, i) ∈ owner (insert a s i) s := by
  unfold owner lookup insert
  have hks : key s < a.size := by rw [hsz]; exact Nat.mod_lt s (by decide)
  have hsz' : (a.modify (key s) (fun xs => (s, i) :: xs)).size = a.size := Array.size_modify
  have hks' : key s < (a.modify (key s) (fun xs => (s, i) :: xs)).size := by rw [hsz']; exact hks
  rw [dif_pos hks', Array.getElem_modify_self]
  exact List.mem_cons_self

private theorem foldlInsertSpec {l : List Nat} {a : Owners} {i : Nat} (hsz : a.size = 1048576) :
    let a' := l.foldl (fun acc s => insert acc s i) a
    a'.size = 1048576 ∧
    (∀ s' j, (s', j) ∈ owner a s' → (s', j) ∈ owner a' s') ∧
    (∀ s ∈ l, (s, i) ∈ owner a' s) := by
  induction l generalizing a with
  | nil => exact ⟨hsz, fun _ _ h => h, by simp⟩
  | cons x xs ih =>
    have hsz1 : (insert a x i).size = 1048576 := (insertSize a x i).trans hsz
    obtain ⟨hsz2, hold, hnew⟩ := ih hsz1
    refine ⟨hsz2, fun s' j hm => hold s' j (insertMemOld hsz hm), ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact hold s i (insertMemNew hsz s i)
    · exact hnew s hmem

private theorem includeStripSpec (vs : Array Strip) {a : Owners} (hsz : a.size = 1048576) (i : Nat) :
    let a' := includeStrip vs a i
    a'.size = 1048576 ∧
    (∀ s' j, (s', j) ∈ owner a s' → (s', j) ∈ owner a' s') ∧
    (∀ s ∈ (entry vs i).sizes, (s, i) ∈ owner a' s) :=
  foldlInsertSpec hsz

private theorem foldlIncludeSpec (vs : Array Strip) {idxs : List Nat} {a : Owners}
    (hsz : a.size = 1048576) :
    let a' := idxs.foldl (includeStrip vs) a
    a'.size = 1048576 ∧
    (∀ s' j, (s', j) ∈ owner a s' → (s', j) ∈ owner a' s') ∧
    (∀ i ∈ idxs, ∀ s ∈ (entry vs i).sizes, (s, i) ∈ owner a' s) := by
  induction idxs generalizing a with
  | nil => exact ⟨hsz, fun _ _ h => h, by simp⟩
  | cons x xs ih =>
    obtain ⟨hsz1, hold1, hnew1⟩ := includeStripSpec vs hsz x
    obtain ⟨hsz2, hold2, hnew2⟩ := ih hsz1
    refine ⟨hsz2, fun s' j hm => hold2 s' j (hold1 s' j hm), ?_⟩
    intro i hi s hs
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact hold2 s i (hnew1 s hs)
    · exact hnew2 i hmem s hs

private theorem indexAllMem {g : Graph} {vs : Array Strip} {j s : Nat}
    (hj : j ∈ indices g) (hs : s ∈ (entry vs j).sizes) :
    (s, j) ∈ owner (indexAll g vs) s := by
  have hsz : (Array.replicate 1048576 ([] : List (Nat × Nat))).size = 1048576 := by simp
  exact (foldlIncludeSpec vs hsz).2.2 j hj s hs

private theorem memIndicesOfValid {g : Graph} {i : Nat} (h : valid g i = true) :
    i ∈ indices g := by
  unfold valid at h
  obtain ⟨hp, hlt⟩ := of_decide_eq_true h
  unfold indices
  exact List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), by omega⟩

theorem auditSound {lo hi : Nat} {gs recipes : String}
    (h : audit Data.heights Data.reserves lo hi gs recipes = true) :
    CertifiedGraph lo hi (graph gs) := by
  let g := graph gs
  let vs := catalog Data.heights Data.reserves lo hi recipes
  let a := indexAll g vs
  have hv : (indices g).all (agrees g vs a) = true := h
  refine ⟨fun i => (entry vs i).sizes, ?_, ?_⟩
  · intro i hi
    have hag := List.all_eq_true.mp hv i (memIndicesOfValid hi)
    simp only [agrees, Bool.and_eq_true, beq_iff_eq] at hag
    rw [← hag.1.2]
    exact entryStripSound hag.1.1
  · intro i j hi hj hedge s hsi hsj
    have hag := List.all_eq_true.mp hv i (memIndicesOfValid hi)
    simp only [agrees, Bool.and_eq_true] at hag
    have hresp := List.all_eq_true.mp hag.2 s hsi
    have hmem := indexAllMem (g := g) (vs := vs) (memIndicesOfValid hj) hsj
    have hq := List.all_eq_true.mp hresp (s, j) hmem
    simp only [beq_self_eq_true, ite_true, Bool.not_eq_true'] at hq
    rw [hq] at hedge
    contradiction

#print axioms auditSound
end Catalog

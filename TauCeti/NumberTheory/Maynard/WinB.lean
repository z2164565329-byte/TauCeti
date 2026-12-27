/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Family
public import TauCeti.NumberTheory.Maynard.Border

/-!
# Successful replacements with new monomial `(4, 5)`

Six integer vectors suffice for the 18 winning choices. Each vector works for
every deletion in the corresponding list since its polynomial is supported
on the smaller family in which all those monomials are omitted at once.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

namespace MaynardSwapCheck

/-- The admissible deletions for the new term indexed by `(4, 5)`. -/
def validB : Finset (ℕ × ℕ) :=
  {(0, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (0, 1), (5, 1), (6, 1),
   (7, 1), (8, 1), (0, 2), (6, 2), (0, 3), (0, 4), (0, 5)}

private def omitB0 : Finset (ℕ × ℕ) :=
  {(6, 2), (0, 0), (9, 0)}

private def termsB0 := insert (4, 5) (maynardMonomials 11 \ omitB0)

private def coeffB0 : ℕ × ℕ → ℚ
  | (1, 0) => -49519578
  | (2, 0) => 4408351926
  | (3, 0) => -192709715568
  | (4, 0) => 3754435317480
  | (5, 0) => -35913256274880
  | (6, 0) => 195361435679760
  | (7, 0) => -1061065392710400
  | (8, 0) => 4677049402099200
  | (10, 0) => -65242387061913600
  | (11, 0) => 127642184154777600
  | (0, 1) => 3295788
  | (1, 1) => 9305262936
  | (2, 1) => -724686812040
  | (3, 1) => 29473562537280
  | (4, 1) => -504000000000000
  | (5, 1) => 3789871411213440
  | (6, 1) => -11229835859020800
  | (7, 1) => 50002926670771200
  | (8, 1) => -382029064610054400
  | (9, 1) => 900443425716172800
  | (0, 2) => -596729400
  | (1, 2) => -679106772000
  | (2, 2) => 43585731443520
  | (3, 2) => -1630511239593600
  | (4, 2) => 23624503381785600
  | (5, 2) => -134226950104800000
  | (7, 2) => 1016147027161728000
  | (0, 3) => 40544658000
  | (1, 3) => 24172420124160
  | (2, 3) => -1130918106245760
  | (3, 3) => 38033043522163200
  | (4, 3) => -413181667775923200
  | (5, 3) => 1940585048891596800
  | (0, 4) => -1233049184640
  | (1, 4) => -426652527571200
  | (2, 4) => 10543838863219200
  | (3, 4) => -297490199440896000
  | (0, 5) => 14274008179200
  | (1, 5) => 3120138345139200
  | (4, 5) => 37452188817179136000
  | _ => 0

private theorem witnessB0 : Crosses termsB0 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsB0 coeffB0 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsB0 coeffB0 <
        gramForm (rowJ 104 fullMomentRow103) termsB0 coeffB0 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffB0 h.1 h.2

private def omitB1 : Finset (ℕ × ℕ) :=
  {(4, 0), (0, 1), (8, 0)}

private def termsB1 := insert (4, 5) (maynardMonomials 11 \ omitB1)

private def coeffB1 : ℕ × ℕ → ℚ
  | (0, 0) => 9339
  | (1, 0) => -51583648
  | (2, 0) => 2290799274
  | (3, 0) => -61702771560
  | (5, 0) => 26756738921520
  | (6, 0) => -378574914881520
  | (7, 0) => 1454215709842560
  | (9, 0) => 10554209146252800
  | (10, 0) => -117889818436051200
  | (11, 0) => 218738804243097600
  | (1, 1) => 11361016944
  | (2, 1) => -501847218840
  | (3, 1) => 16224999063840
  | (4, 1) => -165460630653360
  | (5, 1) => -1671098707797120
  | (6, 1) => 36288000000000000
  | (7, 1) => -113035437383500800
  | (8, 1) => -362706618069734400
  | (9, 1) => 1368240586725196800
  | (0, 2) => -290517720
  | (1, 2) => -954736183440
  | (2, 2) => 37556994242880
  | (3, 2) => -1280194240348800
  | (4, 2) => 17304736679354880
  | (5, 2) => -27219322434931200
  | (6, 2) => -1025803855292832000
  | (7, 2) => 4181905253327155200
  | (0, 3) => 31084981200
  | (1, 3) => 38445499733760
  | (2, 3) => -1134448068257280
  | (3, 3) => 37014285588134400
  | (4, 3) => -478241505811238400
  | (5, 3) => 2536470927010944000
  | (0, 4) => -1223687606400
  | (1, 4) => -754061649868800
  | (2, 4) => 11261335439692800
  | (3, 4) => -289377602733542400
  | (0, 5) => 16900413868800
  | (1, 5) => 6030165991449600
  | (4, 5) => 47314781360630784000
  | _ => 0

private theorem witnessB1 : Crosses termsB1 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsB1 coeffB1 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsB1 coeffB1 <
        gramForm (rowJ 104 fullMomentRow103) termsB1 coeffB1 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffB1 h.1 h.2

private def omitB2 : Finset (ℕ × ℕ) :=
  {(8, 1), (5, 1), (0, 2)}

private def termsB2 := insert (4, 5) (maynardMonomials 11 \ omitB2)

private def coeffB2 : ℕ × ℕ → ℚ
  | (0, 0) => 42612
  | (1, 0) => -70949320
  | (2, 0) => 4715548698
  | (3, 0) => -161646524592
  | (4, 0) => 1577113253160
  | (5, 0) => 20347874136720
  | (6, 0) => -504000000000000
  | (7, 0) => 3448510142878080
  | (8, 0) => -12342987298776960
  | (9, 0) => 47341637511840000
  | (10, 0) => -169422241900665600
  | (11, 0) => 250133630574643200
  | (0, 1) => -5238504
  | (1, 1) => 14351139960
  | (2, 1) => -877638819360
  | (3, 1) => 31292255699280
  | (4, 1) => -402833817066240
  | (6, 1) => 34981984610133120
  | (7, 1) => -171216439282425600
  | (9, 1) => 714774879483033600
  | (1, 2) => -1114054167600
  | (2, 2) => 57899476141920
  | (3, 2) => -2040491853146880
  | (4, 2) => 27576281097711360
  | (5, 2) => -99668741943859200
  | (6, 2) => -745323025380595200
  | (7, 2) => 3583350571330252800
  | (0, 3) => 24566446800
  | (1, 3) => 41678125453440
  | (2, 3) => -1588297797192960
  | (3, 3) => 52091325717580800
  | (4, 3) => -602815919548550400
  | (5, 3) => 2972863111644518400
  | (0, 4) => -1179778763520
  | (1, 4) => -765405982656000
  | (2, 4) => 14892351504307200
  | (3, 4) => -398334098290867200
  | (0, 5) => 17021162188800
  | (1, 5) => 5799904174310400
  | (4, 5) => 54753468695557632000
  | _ => 0

private theorem witnessB2 : Crosses termsB2 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsB2 coeffB2 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsB2 coeffB2 <
        gramForm (rowJ 104 fullMomentRow103) termsB2 coeffB2 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffB2 h.1 h.2

private def omitB3 : Finset (ℕ × ℕ) :=
  {(10, 0), (7, 1), (0, 3), (6, 1)}

private def termsB3 := insert (4, 5) (maynardMonomials 11 \ omitB3)

private def coeffB3 : ℕ × ℕ → ℚ
  | (0, 0) => 66129
  | (1, 0) => -62063684
  | (2, 0) => 4834133436
  | (3, 0) => -198821343384
  | (4, 0) => 3556395383040
  | (5, 0) => -28277985587040
  | (6, 0) => 122762331901440
  | (7, 0) => -1142817634828800
  | (8, 0) => 9364038109534080
  | (9, 0) => -26875230699340800
  | (11, 0) => 66832873075584000
  | (0, 1) => -10363632
  | (1, 1) => 11932684968
  | (2, 1) => -813987633480
  | (3, 1) => 31538568448080
  | (4, 1) => -504000000000000
  | (5, 1) => 2997651916586880
  | (8, 1) => -331190964582508800
  | (9, 1) => 944791457862067200
  | (0, 2) => 485471160
  | (1, 2) => -890086254480
  | (2, 2) => 50042120002560
  | (3, 2) => -1813517743443840
  | (4, 2) => 25717819880067840
  | (5, 2) => -129571056418003200
  | (6, 2) => -219377322277344000
  | (7, 2) => 1812428861052902400
  | (1, 3) => 32277704780160
  | (2, 3) => -1313814748296960
  | (3, 3) => 43198563834316800
  | (4, 3) => -481845275426592000
  | (5, 3) => 2312861744669414400
  | (0, 4) => -532414995840
  | (1, 4) => -577807785676800
  | (2, 4) => 12159703858579200
  | (3, 4) => -330193707959808000
  | (0, 5) => 10057915929600
  | (1, 5) => 4264786434585600
  | (4, 5) => 42717933269915904000
  | _ => 0

private theorem witnessB3 : Crosses termsB3 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsB3 coeffB3 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsB3 coeffB3 <
        gramForm (rowJ 104 fullMomentRow103) termsB3 coeffB3 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffB3 h.1 h.2

private def omitB4 : Finset (ℕ × ℕ) :=
  {(0, 5), (7, 0), (6, 0), (7, 1), (8, 0)}

private def termsB4 := insert (4, 5) (maynardMonomials 11 \ omitB4)

private def coeffB4 : ℕ × ℕ → ℚ
  | (0, 0) => 171266
  | (1, 0) => -77134168
  | (2, 0) => 5161184268
  | (3, 0) => -203187215736
  | (4, 0) => 3328502041800
  | (5, 0) => -19744331784480
  | (9, 0) => 28963576058054400
  | (10, 0) => -175583261668953600
  | (11, 0) => 279835297378560000
  | (0, 1) => -33145926
  | (1, 1) => 15319554072
  | (2, 1) => -897949690080
  | (3, 1) => 33700034410560
  | (4, 1) => -504000000000000
  | (5, 1) => 2380657734000000
  | (6, 1) => 6255031407770880
  | (8, 1) => -502819664684198400
  | (9, 1) => 1346609258628480000
  | (0, 2) => 2394557760
  | (1, 2) => -1182513438720
  | (2, 2) => 57264786870480
  | (3, 2) => -2038458428334720
  | (4, 2) => 27564941443536000
  | (5, 2) => -114609013229088000
  | (6, 2) => -514312534608364800
  | (7, 2) => 2813956225295846400
  | (0, 3) => -76589180640
  | (1, 3) => 44331357611520
  | (2, 3) => -1561998622222080
  | (3, 3) => 51439597410700800
  | (4, 3) => -568845691019020800
  | (5, 3) => 2713897038363033600
  | (0, 4) => 916141726080
  | (1, 4) => -814826141740800
  | (2, 4) => 14850648227923200
  | (3, 4) => -408011051474611200
  | (1, 5) => 6092315491046400
  | (4, 5) => 53431317064629504000
  | _ => 0

private theorem witnessB4 : Crosses termsB4 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsB4 coeffB4 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsB4 coeffB4 <
        gramForm (rowJ 104 fullMomentRow103) termsB4 coeffB4 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffB4 h.1 h.2

private def omitB5 : Finset (ℕ × ℕ) :=
  {(0, 4), (5, 0), (8, 0), (9, 0)}

private def termsB5 := insert (4, 5) (maynardMonomials 11 \ omitB5)

private def coeffB5 : ℕ × ℕ → ℚ
  | (0, 0) => 129154
  | (1, 0) => -81522066
  | (2, 0) => 5479588986
  | (3, 0) => -201953444328
  | (4, 0) => 2723764546560
  | (6, 0) => -257746567019760
  | (7, 0) => 1349802365224320
  | (10, 0) => -63865797057216000
  | (11, 0) => 145329702873062400
  | (0, 1) => -23390820
  | (1, 1) => 16220545608
  | (2, 1) => -977713784880
  | (3, 1) => 35788934916720
  | (4, 1) => -504000000000000
  | (5, 1) => 1311595092662400
  | (6, 1) => 24475942969914240
  | (7, 1) => -118126999910304000
  | (8, 1) => -156539026043769600
  | (9, 1) => 936101768170060800
  | (0, 2) => 1494741600
  | (1, 2) => -1245218954400
  | (2, 2) => 62645090210640
  | (3, 2) => -2219002146910080
  | (4, 2) => 30586808149551360
  | (5, 2) => -126407226997900800
  | (6, 2) => -621557785772985600
  | (7, 2) => 3308513225504256000
  | (0, 3) => -35621359200
  | (1, 3) => 46256694220800
  | (2, 3) => -1683995450094720
  | (3, 3) => 54985143078835200
  | (4, 3) => -631854534375187200
  | (5, 3) => 3095435619505152000
  | (1, 4) => -845203766400000
  | (2, 4) => 15604778208096000
  | (3, 4) => -415631048684544000
  | (0, 5) => 8073492134400
  | (1, 5) => 6352277323392000
  | (4, 5) => 56065425697112832000
  | _ => 0

private theorem witnessB5 : Crosses termsB5 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsB5 coeffB5 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsB5 coeffB5 <
        gramForm (rowJ 104 fullMomentRow103) termsB5 coeffB5 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffB5 h.1 h.2

/-- Each listed deletion gives a polynomial with quotient strictly larger than four. -/
theorem crosses_validB {a : ℕ × ℕ} (ha : a ∈ validB) :
    Crosses (replaceOne a (4, 5)) := by
  have cover : ∀ u ∈ validB,
      u ∈ omitB0 ∨ u ∈ omitB1 ∨ u ∈ omitB2 ∨ u ∈ omitB3 ∨ u ∈ omitB4 ∨ u ∈ omitB5 := by
    decide +kernel
  have transfer {R : Finset (ℕ × ℕ)} (h : a ∈ R)
      (hc : Crosses (insert (4, 5) (maynardMonomials 11 \ R))) :
      Crosses (replaceOne a (4, 5)) := by
    apply hc.mono
    refine insert_subset_insert _ ?_
    intro u hu
    obtain ⟨hu, hnu⟩ := mem_sdiff.mp hu
    exact mem_erase.mpr ⟨fun e ↦ hnu (e.symm ▸ h), hu⟩
  rcases cover _ ha with h | h | h | h | h | h
  · exact transfer h witnessB0
  · exact transfer h witnessB1
  · exact transfer h witnessB2
  · exact transfer h witnessB3
  · exact transfer h witnessB4
  · exact transfer h witnessB5

end MaynardSwapCheck

end TauCeti.SieveMaynard

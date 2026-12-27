/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Family
public import TauCeti.NumberTheory.Maynard.Border

/-!
# Successful replacements with new monomial `(6, 4)`

Six integer vectors suffice for the 28 winning choices. Each vector works for
every deletion in the corresponding list since its polynomial is supported
on the smaller family in which all those monomials are omitted at once.
-/

@[expose] public section

namespace TauCeti.SieveMaynard

open Finset

namespace MaynardSwapCheck

/-- The admissible deletions for the new term indexed by `(6, 4)`. -/
def validA : Finset (ℕ × ℕ) :=
  {(0, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (0, 1),
   (2, 1), (3, 1), (4, 1), (7, 1), (0, 2), (2, 2), (3, 2), (4, 2), (0, 3), (2, 3), (3, 3), (4, 3),
   (5, 3), (0, 4), (2, 4), (3, 4), (0, 5)}

private def omitA0 : Finset (ℕ × ℕ) :=
  {(10, 0), (0, 1), (3, 0), (3, 2), (3, 3)}

private def termsA0 := insert (6, 4) (maynardMonomials 11 \ omitA0)

private def coeffA0 : ℕ × ℕ → ℚ
  | (0, 0) => 11828
  | (1, 0) => -47319930
  | (2, 0) => 1494245928
  | (4, 0) => -966375687000
  | (5, 0) => 23023105729200
  | (6, 0) => -126991556702640
  | (7, 0) => -965583061148160
  | (8, 0) => 12406450583278080
  | (9, 0) => -35763006517056000
  | (11, 0) => 82538037445248000
  | (1, 1) => 9811122264
  | (2, 1) => -266524859280
  | (3, 1) => -298015004880
  | (4, 1) => 158127288207840
  | (5, 1) => -4032000000000000
  | (6, 1) => 31799761646889600
  | (7, 1) => -46208635667712000
  | (8, 1) => -466935275307916800
  | (9, 1) => 1316931134753203200
  | (0, 2) => -281808120
  | (1, 2) => -798228527760
  | (2, 2) => 17833350815280
  | (4, 2) => -6421161457025280
  | (5, 2) => 173133691986528000
  | (6, 2) => -1263745121803718400
  | (7, 2) => 3595174594100812800
  | (0, 3) => 27712999440
  | (1, 3) => 31881576867840
  | (2, 3) => -512473991581440
  | (4, 3) => 52275407716224000
  | (5, 3) => -1668890834924544000
  | (0, 4) => -1028625091200
  | (1, 4) => -631475999481600
  | (2, 4) => 5053196643264000
  | (3, 4) => 33078604612838400
  | (0, 5) => 13692260736000
  | (1, 5) => 5108491709798400
  | (6, 4) => 209507262585933312000
  | _ => 0

private theorem witnessA0 : Crosses termsA0 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsA0 coeffA0 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsA0 coeffA0 <
        gramForm (rowJ 104 fullMomentRow103) termsA0 coeffA0 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffA0 h.1 h.2

private def omitA1 : Finset (ℕ × ℕ) :=
  {(5, 0), (4, 2), (0, 0), (9, 0), (6, 0), (2, 4), (3, 1)}

private def termsA1 := insert (6, 4) (maynardMonomials 11 \ omitA1)

private def coeffA1 : ℕ × ℕ → ℚ
  | (1, 0) => -99876800
  | (2, 0) => 2040451086
  | (3, 0) => -40029685584
  | (4, 0) => 1137018156720
  | (7, 0) => -2160057116327040
  | (8, 0) => 17109501386100480
  | (10, 0) => -267540816400704000
  | (11, 0) => 518625068361523200
  | (0, 1) => 4809804
  | (1, 1) => 21238554360
  | (2, 1) => -263005689720
  | (4, 1) => -43017628494960
  | (5, 1) => -2873691259165440
  | (6, 1) => 36288000000000000
  | (7, 1) => 30121551282009600
  | (8, 1) => -1518709667291308800
  | (9, 1) => 3835288382507366400
  | (0, 2) => -950028480
  | (1, 2) => -1811907025200
  | (2, 2) => 11799951448320
  | (3, 2) => 358490428128000
  | (5, 2) => 186085902609734400
  | (6, 2) => -2288682891309830400
  | (7, 2) => 7814694097115136000
  | (0, 3) => 72048639600
  | (1, 3) => 77761483228800
  | (2, 3) => -193087697201280
  | (3, 3) => -19742751142732800
  | (4, 3) => -64762597145030400
  | (5, 3) => -1232466742078387200
  | (0, 4) => -2487611710080
  | (1, 4) => -1690925932281600
  | (3, 4) => 370522245600460800
  | (0, 5) => 32923975392000
  | (1, 5) => 15153420628684800
  | (6, 4) => 384288591569186304000
  | _ => 0

private theorem witnessA1 : Crosses termsA1 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsA1 coeffA1 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsA1 coeffA1 <
        gramForm (rowJ 104 fullMomentRow103) termsA1 coeffA1 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffA1 h.1 h.2

private def omitA2 : Finset (ℕ × ℕ) :=
  {(5, 3), (8, 0), (4, 1), (0, 2), (2, 3), (3, 1)}

private def termsA2 := insert (6, 4) (maynardMonomials 11 \ omitA2)

private def coeffA2 : ℕ × ℕ → ℚ
  | (0, 0) => 26997
  | (1, 0) => -50958432
  | (2, 0) => 824634756
  | (3, 0) => -6082292928
  | (4, 0) => -229972930440
  | (5, 0) => 22917673055520
  | (6, 0) => -307380463961760
  | (7, 0) => 1034533003271040
  | (9, 0) => 23286077585568000
  | (10, 0) => -176852151317318400
  | (11, 0) => 301291034984755200
  | (0, 1) => -3360606
  | (1, 1) => 10936492344
  | (2, 1) => -113827816080
  | (5, 1) => -2712106808691840
  | (6, 1) => 36288000000000000
  | (7, 1) => -79599036167884800
  | (8, 1) => -555333204533184000
  | (9, 1) => 1732636081888588800
  | (1, 2) => -935623167120
  | (2, 2) => 4436592481440
  | (3, 2) => 122183802074880
  | (4, 2) => 2366640222508800
  | (5, 2) => 91070837014348800
  | (6, 2) => -1376912113355116800
  | (7, 2) => 4757099291221939200
  | (0, 3) => 16998201360
  | (1, 3) => 40305984042240
  | (3, 3) => -9661554301996800
  | (4, 3) => -108387472951296000
  | (0, 4) => -868868622720
  | (1, 4) => -888966223488000
  | (2, 4) => -2142877165228800
  | (3, 4) => 231329562000768000
  | (0, 5) => 13510519545600
  | (1, 5) => 8227884728448000
  | (6, 4) => 178358993978989824000
  | _ => 0

private theorem witnessA2 : Crosses termsA2 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsA2 coeffA2 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsA2 coeffA2 <
        gramForm (rowJ 104 fullMomentRow103) termsA2 coeffA2 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffA2 h.1 h.2

private def omitA3 : Finset (ℕ × ℕ) :=
  {(3, 4), (0, 3), (7, 0), (4, 3), (4, 0)}

private def termsA3 := insert (6, 4) (maynardMonomials 11 \ omitA3)

private def coeffA3 : ℕ × ℕ → ℚ
  | (0, 0) => 98445
  | (1, 0) => -90349272
  | (2, 0) => 4214644380
  | (3, 0) => -78058868112
  | (5, 0) => 22123433828880
  | (6, 0) => -211823707838400
  | (8, 0) => 4908798383489280
  | (9, 0) => 9142765849324800
  | (10, 0) => -148750735014604800
  | (11, 0) => 271362210773068800
  | (0, 1) => -15487092
  | (1, 1) => 17815499160
  | (2, 1) => -700172007960
  | (3, 1) => 10625924322720
  | (4, 1) => 39120318911520
  | (5, 1) => -3947563438439040
  | (6, 1) => 36288000000000000
  | (7, 1) => -45184063906195200
  | (8, 1) => -658479229180819200
  | (9, 1) => 1816115642004787200
  | (0, 2) => 728870640
  | (1, 2) => -1372576971600
  | (2, 2) => 42681320660160
  | (3, 2) => -509790301493760
  | (4, 2) => -2283590703744000
  | (5, 2) => 192408308598643200
  | (6, 2) => -1595397409075008000
  | (7, 2) => 4707499813170739200
  | (1, 3) => 51818931158400
  | (2, 3) => -1117805114482560
  | (3, 3) => 8989590910003200
  | (5, 3) => -2013114240608486400
  | (0, 4) => -809417992320
  | (1, 4) => -970378678080000
  | (2, 4) => 10229847845817600
  | (0, 5) => 15386010393600
  | (1, 5) => 7453521161856000
  | (6, 4) => 295232055854351616000
  | _ => 0

private theorem witnessA3 : Crosses termsA3 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsA3 coeffA3 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsA3 coeffA3 <
        gramForm (rowJ 104 fullMomentRow103) termsA3 coeffA3 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffA3 h.1 h.2

private def omitA4 : Finset (ℕ × ℕ) :=
  {(0, 5), (2, 0), (2, 2), (2, 1), (8, 0), (4, 3)}

private def termsA4 := insert (6, 4) (maynardMonomials 11 \ omitA4)

private def coeffA4 : ℕ × ℕ → ℚ
  | (0, 0) => 108107
  | (1, 0) => -45044778
  | (3, 0) => 33039835224
  | (4, 0) => -1093241763360
  | (5, 0) => 29005913440800
  | (6, 0) => -297341283511440
  | (7, 0) => 882875907889920
  | (9, 0) => 23234227335244800
  | (10, 0) => -167186334960691200
  | (11, 0) => 279559326833740800
  | (0, 1) => -22289490
  | (1, 1) => 10136491416
  | (3, 1) => -5592782922480
  | (4, 1) => 135346676955840
  | (5, 1) => -3755085818400000
  | (6, 1) => 36288000000000000
  | (7, 1) => -69398802127872000
  | (8, 1) => -522228888910713600
  | (9, 1) => 1575914366830003200
  | (0, 2) => 1722818640
  | (1, 2) => -903630465360
  | (3, 2) => 355265473086720
  | (4, 2) => -4379642312048640
  | (5, 2) => 144680720682355200
  | (6, 2) => -1389208496408409600
  | (7, 2) => 4398458067187430400
  | (0, 3) => -59164958160
  | (1, 3) => 39961399564800
  | (2, 3) => 12643295857920
  | (3, 3) => -11168800484486400
  | (5, 3) => -886541280370099200
  | (0, 4) => 761688385920
  | (1, 4) => -882721911456000
  | (2, 4) => -753198441811200
  | (3, 4) => 177472590793344000
  | (1, 5) => 7930012793472000
  | (6, 4) => 195762366610626816000
  | _ => 0

private theorem witnessA4 : Crosses termsA4 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsA4 coeffA4 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsA4 coeffA4 <
        gramForm (rowJ 104 fullMomentRow103) termsA4 coeffA4 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffA4 h.1 h.2

private def omitA5 : Finset (ℕ × ℕ) :=
  {(7, 1), (0, 4), (9, 0), (3, 0), (4, 3), (2, 4), (4, 0)}

private def termsA5 := insert (6, 4) (maynardMonomials 11 \ omitA5)

private def coeffA5 : ℕ × ℕ → ℚ
  | (0, 0) => 120502
  | (1, 0) => -80696300
  | (2, 0) => 1035544152
  | (5, 0) => 12732943393440
  | (6, 0) => -90093252614400
  | (7, 0) => -1343595268713600
  | (8, 0) => 12737905536343680
  | (10, 0) => -206357787275270400
  | (11, 0) => 401079037077734400
  | (0, 1) => -22873434
  | (1, 1) => 17483431152
  | (2, 1) => -131847961800
  | (3, 1) => -3869636164560
  | (4, 1) => 72472564881360
  | (5, 1) => -3636509934677760
  | (6, 1) => 36288000000000000
  | (8, 1) => -1152632570230310400
  | (9, 1) => 2967573183229670400
  | (0, 2) => 1551562080
  | (1, 2) => -1512477992160
  | (2, 2) => 6055709269680
  | (3, 2) => 430530711649920
  | (4, 2) => -4075589855715840
  | (5, 2) => 193460092774905600
  | (6, 2) => -1966422870325267200
  | (7, 2) => 6406391589829862400
  | (0, 3) => -39679239600
  | (1, 3) => 65403389479680
  | (2, 3) => -106615950779520
  | (3, 3) => -17048895630278400
  | (5, 3) => -1498319671880908800
  | (1, 4) => -1421894302617600
  | (3, 4) => 281498832094233600
  | (0, 5) => 10545818976000
  | (1, 5) => 12628348366233600
  | (6, 4) => 325426420470767616000
  | _ => 0

private theorem witnessA5 : Crosses termsA5 := by
  have h : 0 < gramForm (rowI 104 fullMomentRow104) termsA5 coeffA5 ∧
      4 * gramForm (rowI 104 fullMomentRow104) termsA5 coeffA5 <
        gramForm (rowJ 104 fullMomentRow103) termsA5 coeffA5 := by
    decide +kernel
  exact crosses_of_gram (by decide +kernel) coeffA5 h.1 h.2

/-- Each listed deletion gives a polynomial with quotient strictly larger than four. -/
theorem crosses_validA {a : ℕ × ℕ} (ha : a ∈ validA) :
    Crosses (replaceOne a (6, 4)) := by
  have cover : ∀ u ∈ validA,
      u ∈ omitA0 ∨ u ∈ omitA1 ∨ u ∈ omitA2 ∨ u ∈ omitA3 ∨ u ∈ omitA4 ∨ u ∈ omitA5 := by
    decide +kernel
  have transfer {R : Finset (ℕ × ℕ)} (h : a ∈ R)
      (hc : Crosses (insert (6, 4) (maynardMonomials 11 \ R))) :
      Crosses (replaceOne a (6, 4)) := by
    apply hc.mono
    refine insert_subset_insert _ ?_
    intro u hu
    obtain ⟨hu, hnu⟩ := mem_sdiff.mp hu
    exact mem_erase.mpr ⟨fun e ↦ hnu (e.symm ▸ h), hu⟩
  rcases cover _ ha with h | h | h | h | h | h
  · exact transfer h witnessA0
  · exact transfer h witnessA1
  · exact transfer h witnessA2
  · exact transfer h witnessA3
  · exact transfer h witnessA4
  · exact transfer h witnessA5

end MaynardSwapCheck

end TauCeti.SieveMaynard

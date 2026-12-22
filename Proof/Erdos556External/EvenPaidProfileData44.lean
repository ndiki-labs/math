module
import all Erdos556External.EvenPaidNumerics
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private paid profile certificate for the half-length 44. -/
namespace Erdos556External.EvenPaidProfileData44

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenPaidNumerics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<175 then
    if s<87 then
      if s<43 then
        if s<21 then
          if s<10 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<7 then
                10+5*(s-5)
              else
                if s<8 then
                  21
                else
                  28+8*(s-8)
          else
            if s<15 then
              if s<12 then
                45+10*(s-10)
              else
                if s<13 then
                  66
                else
                  78+13*(s-13)
            else
              if s<18 then
                if s<16 then
                  105
                else
                  120+16*(s-16)
              else
                if s<19 then
                  153
                else
                  171+19*(s-19)
        else
          if s<32 then
            if s<26 then
              if s<23 then
                210+21*(s-21)
              else
                if s<24 then
                  253
                else
                  276+24*(s-24)
            else
              if s<29 then
                if s<27 then
                  325
                else
                  351+27*(s-27)
              else
                if s<30 then
                  406
                else
                  435+30*(s-30)
          else
            if s<37 then
              if s<34 then
                496+32*(s-32)
              else
                if s<35 then
                  561
                else
                  595+35*(s-35)
            else
              if s<40 then
                if s<38 then
                  666
                else
                  703+38*(s-38)
              else
                if s<41 then
                  780
                else
                  820+41*(s-41)
      else
        if s<65 then
          if s<54 then
            if s<48 then
              if s<45 then
                903+43*(s-43)
              else
                if s<46 then
                  990
                else
                  1035+46*(s-46)
            else
              if s<51 then
                if s<49 then
                  1128
                else
                  1176+49*(s-49)
              else
                if s<52 then
                  1275
                else
                  1326+52*(s-52)
          else
            if s<59 then
              if s<56 then
                1431+54*(s-54)
              else
                if s<57 then
                  1540
                else
                  1596+57*(s-57)
            else
              if s<62 then
                if s<60 then
                  1711
                else
                  1770+60*(s-60)
              else
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
        else
          if s<76 then
            if s<70 then
              if s<67 then
                2080+65*(s-65)
              else
                if s<68 then
                  2211
                else
                  2278+68*(s-68)
            else
              if s<73 then
                if s<71 then
                  2415
                else
                  2485+71*(s-71)
              else
                if s<74 then
                  2628
                else
                  2701+74*(s-74)
          else
            if s<81 then
              if s<78 then
                2850+76*(s-76)
              else
                if s<79 then
                  3003
                else
                  3081+79*(s-79)
            else
              if s<84 then
                if s<82 then
                  3240
                else
                  3321+82*(s-82)
              else
                if s<85 then
                  3486
                else
                  3570+85*(s-85)
    else
      if s<131 then
        if s<109 then
          if s<98 then
            if s<92 then
              if s<89 then
                3741+1*(s-87)
              else
                if s<90 then
                  3744
                else
                  3747+4*(s-90)
            else
              if s<95 then
                if s<93 then
                  3756
                else
                  3762+7*(s-93)
              else
                if s<96 then
                  3777
                else
                  3786+10*(s-96)
          else
            if s<103 then
              if s<100 then
                3807+12*(s-98)
              else
                if s<101 then
                  3832
                else
                  3846+15*(s-101)
            else
              if s<106 then
                if s<104 then
                  3877
                else
                  3894+18*(s-104)
              else
                if s<107 then
                  3931
                else
                  3951+21*(s-107)
        else
          if s<120 then
            if s<114 then
              if s<111 then
                3994+23*(s-109)
              else
                if s<112 then
                  4041
                else
                  4066+26*(s-112)
            else
              if s<117 then
                if s<115 then
                  4119
                else
                  4147+29*(s-115)
              else
                if s<118 then
                  4206
                else
                  4237+32*(s-118)
          else
            if s<125 then
              if s<122 then
                4302+34*(s-120)
              else
                if s<123 then
                  4371
                else
                  4407+37*(s-123)
            else
              if s<128 then
                if s<126 then
                  4482
                else
                  4521+40*(s-126)
              else
                if s<129 then
                  4602
                else
                  4644+43*(s-129)
      else
        if s<153 then
          if s<142 then
            if s<136 then
              if s<133 then
                4731+45*(s-131)
              else
                if s<134 then
                  4822
                else
                  4869+48*(s-134)
            else
              if s<139 then
                if s<137 then
                  4966
                else
                  5016+51*(s-137)
              else
                if s<140 then
                  5119
                else
                  5172+54*(s-140)
          else
            if s<147 then
              if s<144 then
                5281+56*(s-142)
              else
                if s<145 then
                  5394
                else
                  5452+59*(s-145)
            else
              if s<150 then
                if s<148 then
                  5571
                else
                  5632+62*(s-148)
              else
                if s<151 then
                  5757
                else
                  5821+65*(s-151)
        else
          if s<164 then
            if s<158 then
              if s<155 then
                5952+67*(s-153)
              else
                if s<156 then
                  6087
                else
                  6156+70*(s-156)
            else
              if s<161 then
                if s<159 then
                  6297
                else
                  6369+73*(s-159)
              else
                if s<162 then
                  6516
                else
                  6591+76*(s-162)
          else
            if s<169 then
              if s<166 then
                6744+78*(s-164)
              else
                if s<167 then
                  6901
                else
                  6981+81*(s-167)
            else
              if s<172 then
                if s<170 then
                  7144
                else
                  7227+84*(s-170)
              else
                if s<173 then
                  7396
                else
                  7482+87*(s-173)
  else
    if s<262 then
      if s<218 then
        if s<196 then
          if s<185 then
            if s<180 then
              if s<177 then
                7745+49*(s-175)
              else
                7844+50*(s-177)
            else
              7994+51*(s-180)
          else
            if s<190 then
              if s<187 then
                8250+52*(s-185)
              else
                if s<188 then
                  8354
                else
                  8406+53*(s-188)
            else
              if s<193 then
                8512+53*(s-190)
              else
                8672+54*(s-193)
        else
          if s<207 then
            if s<201 then
              8834+55*(s-196)
            else
              if s<204 then
                9110+56*(s-201)
              else
                9278+57*(s-204)
          else
            if s<212 then
              if s<209 then
                9449+57*(s-207)
              else
                9564+58*(s-209)
            else
              if s<215 then
                9738+59*(s-212)
              else
                if s<216 then
                  9915
                else
                  9974+60*(s-216)
      else
        if s<240 then
          if s<229 then
            if s<223 then
              if s<220 then
                10094+60*(s-218)
              else
                10214+61*(s-220)
            else
              if s<226 then
                if s<224 then
                  10397
                else
                  10458+62*(s-224)
              else
                10582+62*(s-226)
          else
            if s<234 then
              if s<231 then
                10769+63*(s-229)
              else
                if s<232 then
                  10895
                else
                  10958+64*(s-232)
            else
              if s<237 then
                11086+64*(s-234)
              else
                11279+65*(s-237)
        else
          if s<251 then
            if s<245 then
              11474+66*(s-240)
            else
              if s<248 then
                11805+67*(s-245)
              else
                12006+68*(s-248)
          else
            if s<256 then
              if s<253 then
                12210+68*(s-251)
              else
                12347+69*(s-253)
            else
              if s<259 then
                12554+70*(s-256)
              else
                if s<260 then
                  12764
                else
                  12834+71*(s-260)
    else
      if s<306 then
        if s<284 then
          if s<273 then
            if s<267 then
              if s<264 then
                12976+71*(s-262)
              else
                13118+72*(s-264)
            else
              if s<270 then
                if s<268 then
                  13334
                else
                  13406+73*(s-268)
              else
                13552+73*(s-270)
          else
            if s<278 then
              if s<275 then
                13772+74*(s-273)
              else
                if s<276 then
                  13920
                else
                  13994+75*(s-276)
            else
              if s<281 then
                14144+75*(s-278)
              else
                14370+76*(s-281)
        else
          if s<295 then
            if s<289 then
              14598+77*(s-284)
            else
              if s<292 then
                14984+78*(s-289)
              else
                15218+79*(s-292)
          else
            if s<300 then
              if s<297 then
                15455+79*(s-295)
              else
                15614+80*(s-297)
            else
              if s<303 then
                15854+81*(s-300)
              else
                if s<304 then
                  16097
                else
                  16178+82*(s-304)
      else
        if s<328 then
          if s<317 then
            if s<311 then
              if s<308 then
                16342+82*(s-306)
              else
                16506+83*(s-308)
            else
              if s<314 then
                if s<312 then
                  16755
                else
                  16838+84*(s-312)
              else
                17006+84*(s-314)
          else
            if s<322 then
              if s<319 then
                17259+85*(s-317)
              else
                if s<320 then
                  17429
                else
                  17514+86*(s-320)
            else
              if s<325 then
                17686+86*(s-322)
              else
                17945+87*(s-325)
        else
          if s<339 then
            if s<333 then
              18206+88*(s-328)
            else
              if s<336 then
                18647+89*(s-333)
              else
                18914+90*(s-336)
          else
            if s<344 then
              if s<341 then
                19184+90*(s-339)
              else
                19365+91*(s-341)
            else
              if s<347 then
                19638+92*(s-344)
              else
                if s<348 then
                  19914
                else
                  20006+93*(s-348)

private theorem slice_0 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 38=true := by decide +kernel

private theorem slice_39 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 39=true := by decide +kernel

private theorem slice_40 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 40=true := by decide +kernel

private theorem slice_41 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 41=true := by decide +kernel

private theorem slice_42 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 42=true := by decide +kernel

private theorem slice_43 :
    FiniteBooleanRows.slice 350 8 (row 44 values) 43=true := by decide +kernel

private theorem rows : (List.range (order 44+1)).all (row 44 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<44 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨
    i=41 ∨ i=42 ∨ i=43 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33
  · exact slice_34
  · exact slice_35
  · exact slice_36
  · exact slice_37
  · exact slice_38
  · exact slice_39
  · exact slice_40
  · exact slice_41
  · exact slice_42
  · exact slice_43

theorem profile : Nonempty (Profile 44) :=
  profile_from_rows 44 (by decide) values rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenPaidProfileData44

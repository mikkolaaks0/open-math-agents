import TriangleBinFromCheck
import TriangleDomainSize
import TriangleCodeDomain
import TriangleGroup00
import TriangleGroup01
import TriangleGroup02
import TriangleGroup03
import TriangleGroup04
import TriangleGroup05
import TriangleGroup06
import TriangleGroup07
import TriangleGroup08
import TriangleGroup09
import TriangleGroup10
import TriangleGroup11
import TriangleGroup12
import TriangleGroup13
import TriangleGroup14
import TriangleGroup15
import TriangleGroup16
import TriangleGroup17
import TriangleGroup18
import TriangleGroup19
import TriangleGroup20
import TriangleGroup21
import TriangleGroup22
import TriangleGroup23
import TriangleGroup24
import TriangleGroup25
import TriangleGroup26
import TriangleGroup27
import TriangleGroup28
import TriangleGroup29
import TriangleGroup30
import TriangleGroup31
import TriangleGroup32
import TriangleGroup33
import TriangleGroup34

namespace TriangleRecords

private theorem b0_1 : WitnessBin 0 2 0 :=
  bin_of_check cert0000 (by decide +kernel)

private theorem b1_2 : WitnessBin 2 62 4 :=
  bin_of_check cert0001 (by decide +kernel)

private theorem b0_2 : WitnessBin 0 62 4 :=
  witness_join (by decide) (by decide) b0_1 b1_2

private theorem b2_3 : WitnessBin 62 1574 54 :=
  bin_of_check cert0002 (by decide +kernel)

private theorem b3_4 : WitnessBin 1574 5759 108 :=
  bin_of_check cert0003 (by decide +kernel)

private theorem b2_4 : WitnessBin 62 5759 162 :=
  witness_join (by decide) (by decide) b2_3 b3_4

private theorem b0_4 : WitnessBin 0 5759 166 :=
  witness_join (by decide) (by decide) b0_2 b2_4

private theorem b4_5 : WitnessBin 5759 24254 361 :=
  bin_of_check cert0004 (by decide +kernel)

private theorem b5_6 : WitnessBin 24254 51974 450 :=
  bin_of_check cert0005 (by decide +kernel)

private theorem b4_6 : WitnessBin 5759 51974 811 :=
  witness_join (by decide) (by decide) b4_5 b5_6

private theorem b6_7 : WitnessBin 51974 80639 409 :=
  bin_of_check cert0006 (by decide +kernel)

private theorem b7_8 : WitnessBin 80639 172799 1160 :=
  bin_of_check cert0007 (by decide +kernel)

private theorem b6_8 : WitnessBin 51974 172799 1569 :=
  witness_join (by decide) (by decide) b6_7 b7_8

private theorem b4_8 : WitnessBin 5759 172799 2380 :=
  witness_join (by decide) (by decide) b4_6 b6_8

private theorem b0_8 : WitnessBin 0 172799 2546 :=
  witness_join (by decide) (by decide) b0_4 b4_8

private theorem b8_9 : WitnessBin 172799 322559 1625 :=
  bin_of_check cert0008 (by decide +kernel)

private theorem b9_10 : WitnessBin 322559 403199 813 :=
  bin_of_check cert0009 (by decide +kernel)

private theorem b8_10 : WitnessBin 172799 403199 2438 :=
  witness_join (by decide) (by decide) b8_9 b9_10

private theorem b10_11 : WitnessBin 403199 857702 4096 :=
  bin_of_check cert0010 (by decide +kernel)

private theorem b11_12 : WitnessBin 857702 1209599 2818 :=
  bin_of_check cert0011 (by decide +kernel)

private theorem b10_12 : WitnessBin 403199 1209599 6914 :=
  witness_join (by decide) (by decide) b10_11 b11_12

private theorem b8_12 : WitnessBin 172799 1209599 9352 :=
  witness_join (by decide) (by decide) b8_10 b10_12

private theorem b12_13 : WitnessBin 1209599 1756894 4096 :=
  bin_of_check cert0012 (by decide +kernel)

private theorem b13_14 : WitnessBin 1756894 2346398 4096 :=
  bin_of_check cert0013 (by decide +kernel)

private theorem b12_14 : WitnessBin 1209599 2346398 8192 :=
  witness_join (by decide) (by decide) b12_13 b13_14

private theorem b14_15 : WitnessBin 2346398 2822399 3167 :=
  bin_of_check cert0014 (by decide +kernel)

private theorem b15_16 : WitnessBin 2822399 3467042 4096 :=
  bin_of_check cert0015 (by decide +kernel)

private theorem b16_17 : WitnessBin 3467042 4143374 4096 :=
  bin_of_check cert0016 (by decide +kernel)

private theorem b15_17 : WitnessBin 2822399 4143374 8192 :=
  witness_join (by decide) (by decide) b15_16 b16_17

private theorem b14_17 : WitnessBin 2346398 4143374 11359 :=
  witness_join (by decide) (by decide) b14_15 b15_17

private theorem b12_17 : WitnessBin 1209599 4143374 19551 :=
  witness_join (by decide) (by decide) b12_14 b14_17

private theorem b8_17 : WitnessBin 172799 4143374 28903 :=
  witness_join (by decide) (by decide) b8_12 b12_17

private theorem b0_17 : WitnessBin 0 4143374 31449 :=
  witness_join (by decide) (by decide) b0_8 b8_17

private theorem b17_18 : WitnessBin 4143374 4435199 1747 :=
  bin_of_check cert0017 (by decide +kernel)

private theorem b18_19 : WitnessBin 4435199 5143214 4097 :=
  bin_of_check cert0018 (by decide +kernel)

private theorem b17_19 : WitnessBin 4143374 5143214 5844 :=
  witness_join (by decide) (by decide) b17_18 b18_19

private theorem b19_20 : WitnessBin 5143214 5873279 4099 :=
  bin_of_check cert0019 (by decide +kernel)

private theorem b20_21 : WitnessBin 5873279 6617599 4096 :=
  bin_of_check cert0020 (by decide +kernel)

private theorem b19_21 : WitnessBin 5143214 6617599 8195 :=
  witness_join (by decide) (by decide) b19_20 b20_21

private theorem b17_21 : WitnessBin 4143374 6617599 14039 :=
  witness_join (by decide) (by decide) b17_19 b19_21

private theorem b21_22 : WitnessBin 6617599 7388095 4097 :=
  bin_of_check cert0021 (by decide +kernel)

private theorem b22_23 : WitnessBin 7388095 8170574 4096 :=
  bin_of_check cert0022 (by decide +kernel)

private theorem b21_23 : WitnessBin 6617599 8170574 8193 :=
  witness_join (by decide) (by decide) b21_22 b22_23

private theorem b23_24 : WitnessBin 8170574 8870399 3577 :=
  bin_of_check cert0023 (by decide +kernel)

private theorem b24_25 : WitnessBin 8870399 9687614 4098 :=
  bin_of_check cert0024 (by decide +kernel)

private theorem b23_25 : WitnessBin 8170574 9687614 7675 :=
  witness_join (by decide) (by decide) b23_24 b24_25

private theorem b21_25 : WitnessBin 6617599 9687614 15868 :=
  witness_join (by decide) (by decide) b21_23 b23_25

private theorem b17_25 : WitnessBin 4143374 9687614 29907 :=
  witness_join (by decide) (by decide) b17_21 b21_25

private theorem b25_26 : WitnessBin 9687614 10521554 4096 :=
  bin_of_check cert0025 (by decide +kernel)

private theorem b26_27 : WitnessBin 10521554 11363839 4096 :=
  bin_of_check cert0026 (by decide +kernel)

private theorem b25_27 : WitnessBin 9687614 11363839 8192 :=
  witness_join (by decide) (by decide) b25_26 b26_27

private theorem b27_28 : WitnessBin 11363839 12227519 4096 :=
  bin_of_check cert0027 (by decide +kernel)

private theorem b28_29 : WitnessBin 12227519 13099519 4096 :=
  bin_of_check cert0028 (by decide +kernel)

private theorem b27_29 : WitnessBin 11363839 13099519 8192 :=
  witness_join (by decide) (by decide) b27_28 b28_29

private theorem b25_29 : WitnessBin 9687614 13099519 16384 :=
  witness_join (by decide) (by decide) b25_27 b27_29

private theorem b29_30 : WitnessBin 13099519 13980374 4096 :=
  bin_of_check cert0029 (by decide +kernel)

private theorem b30_31 : WitnessBin 13980374 14883938 4100 :=
  bin_of_check cert0030 (by decide +kernel)

private theorem b29_31 : WitnessBin 13099519 14883938 8196 :=
  witness_join (by decide) (by decide) b29_30 b30_31

private theorem b31_32 : WitnessBin 14883938 15523199 2873 :=
  bin_of_check cert0031 (by decide +kernel)

private theorem b32_33 : WitnessBin 15523199 16434914 4097 :=
  bin_of_check cert0032 (by decide +kernel)

private theorem b33_34 : WitnessBin 16434914 17367794 4096 :=
  bin_of_check cert0033 (by decide +kernel)

private theorem b32_34 : WitnessBin 15523199 17367794 8193 :=
  witness_join (by decide) (by decide) b32_33 b33_34

private theorem b31_34 : WitnessBin 14883938 17367794 11066 :=
  witness_join (by decide) (by decide) b31_32 b32_34

private theorem b29_34 : WitnessBin 13099519 17367794 19262 :=
  witness_join (by decide) (by decide) b29_31 b31_34

private theorem b25_34 : WitnessBin 9687614 17367794 35646 :=
  witness_join (by decide) (by decide) b25_29 b29_34

private theorem b17_34 : WitnessBin 4143374 17367794 65553 :=
  witness_join (by decide) (by decide) b17_25 b25_34

private theorem b0_34 : WitnessBin 0 17367794 97002 :=
  witness_join (by decide) (by decide) b0_17 b17_34

private theorem b34_35 : WitnessBin 17367794 17740799 1619 :=
  bin_of_check cert0034 (by decide +kernel)

private theorem b35_36 : WitnessBin 17740799 18675062 4096 :=
  bin_of_check cert0035 (by decide +kernel)

private theorem b34_36 : WitnessBin 17367794 18675062 5715 :=
  witness_join (by decide) (by decide) b34_35 b35_36

private theorem b36_37 : WitnessBin 18675062 19642367 4100 :=
  bin_of_check cert0036 (by decide +kernel)

private theorem b37_38 : WitnessBin 19642367 20606975 4096 :=
  bin_of_check cert0037 (by decide +kernel)

private theorem b36_38 : WitnessBin 18675062 20606975 8196 :=
  witness_join (by decide) (by decide) b36_37 b37_38

private theorem b34_38 : WitnessBin 17367794 20606975 13911 :=
  witness_join (by decide) (by decide) b34_36 b36_38

private theorem b38_39 : WitnessBin 20606975 21582959 4096 :=
  bin_of_check cert0038 (by decide +kernel)

private theorem b39_40 : WitnessBin 21582959 22568030 4096 :=
  bin_of_check cert0039 (by decide +kernel)

private theorem b38_40 : WitnessBin 20606975 22568030 8192 :=
  witness_join (by decide) (by decide) b38_39 b39_40

private theorem b40_41 : WitnessBin 22568030 23570159 4099 :=
  bin_of_check cert0040 (by decide +kernel)

private theorem b41_42 : WitnessBin 23570159 24575359 4099 :=
  bin_of_check cert0041 (by decide +kernel)

private theorem b40_42 : WitnessBin 22568030 24575359 8198 :=
  witness_join (by decide) (by decide) b40_41 b41_42

private theorem b38_42 : WitnessBin 20606975 24575359 16390 :=
  witness_join (by decide) (by decide) b38_40 b40_42

private theorem b34_42 : WitnessBin 17367794 24575359 30301 :=
  witness_join (by decide) (by decide) b34_38 b38_42

private theorem b42_43 : WitnessBin 24575359 25586054 4098 :=
  bin_of_check cert0042 (by decide +kernel)

private theorem b43_44 : WitnessBin 25586054 26611874 4100 :=
  bin_of_check cert0043 (by decide +kernel)

private theorem b42_44 : WitnessBin 24575359 26611874 8198 :=
  witness_join (by decide) (by decide) b42_43 b43_44

private theorem b44_45 : WitnessBin 26611874 27646079 4096 :=
  bin_of_check cert0044 (by decide +kernel)

private theorem b45_46 : WitnessBin 27646079 28689599 4096 :=
  bin_of_check cert0045 (by decide +kernel)

private theorem b44_46 : WitnessBin 26611874 28689599 8192 :=
  witness_join (by decide) (by decide) b44_45 b45_46

private theorem b42_46 : WitnessBin 24575359 28689599 16390 :=
  witness_join (by decide) (by decide) b42_44 b44_46

private theorem b46_47 : WitnessBin 28689599 29733934 4096 :=
  bin_of_check cert0046 (by decide +kernel)

private theorem b47_48 : WitnessBin 29733934 30784610 4096 :=
  bin_of_check cert0047 (by decide +kernel)

private theorem b46_48 : WitnessBin 28689599 30784610 8192 :=
  witness_join (by decide) (by decide) b46_47 b47_48

private theorem b48_49 : WitnessBin 30784610 31849414 4096 :=
  bin_of_check cert0048 (by decide +kernel)

private theorem b49_50 : WitnessBin 31849414 32927999 4104 :=
  bin_of_check cert0049 (by decide +kernel)

private theorem b50_51 : WitnessBin 32927999 34005374 4096 :=
  bin_of_check cert0050 (by decide +kernel)

private theorem b49_51 : WitnessBin 31849414 34005374 8200 :=
  witness_join (by decide) (by decide) b49_50 b50_51

private theorem b48_51 : WitnessBin 30784610 34005374 12296 :=
  witness_join (by decide) (by decide) b48_49 b49_51

private theorem b46_51 : WitnessBin 28689599 34005374 20488 :=
  witness_join (by decide) (by decide) b46_48 b48_51

private theorem b42_51 : WitnessBin 24575359 34005374 36878 :=
  witness_join (by decide) (by decide) b42_46 b46_51

private theorem b34_51 : WitnessBin 17367794 34005374 67179 :=
  witness_join (by decide) (by decide) b34_42 b42_51

private theorem b51_52 : WitnessBin 34005374 35095394 4096 :=
  bin_of_check cert0051 (by decide +kernel)

private theorem b52_53 : WitnessBin 35095394 36192254 4097 :=
  bin_of_check cert0052 (by decide +kernel)

private theorem b51_53 : WitnessBin 34005374 36192254 8193 :=
  witness_join (by decide) (by decide) b51_52 b52_53

private theorem b53_54 : WitnessBin 36192254 37297742 4096 :=
  bin_of_check cert0053 (by decide +kernel)

private theorem b54_55 : WitnessBin 37297742 38414870 4097 :=
  bin_of_check cert0054 (by decide +kernel)

private theorem b53_55 : WitnessBin 36192254 38414870 8193 :=
  witness_join (by decide) (by decide) b53_54 b54_55

private theorem b51_55 : WitnessBin 34005374 38414870 16386 :=
  witness_join (by decide) (by decide) b51_53 b53_55

private theorem b55_56 : WitnessBin 38414870 39535999 4096 :=
  bin_of_check cert0055 (by decide +kernel)

private theorem b56_57 : WitnessBin 39535999 40653374 4097 :=
  bin_of_check cert0056 (by decide +kernel)

private theorem b55_57 : WitnessBin 38414870 40653374 8193 :=
  witness_join (by decide) (by decide) b55_56 b56_57

private theorem b57_58 : WitnessBin 40653374 41783294 4099 :=
  bin_of_check cert0057 (by decide +kernel)

private theorem b58_59 : WitnessBin 41783294 42923374 4097 :=
  bin_of_check cert0058 (by decide +kernel)

private theorem b57_59 : WitnessBin 40653374 42923374 8196 :=
  witness_join (by decide) (by decide) b57_58 b58_59

private theorem b55_59 : WitnessBin 38414870 42923374 16389 :=
  witness_join (by decide) (by decide) b55_57 b57_59

private theorem b51_59 : WitnessBin 34005374 42923374 32775 :=
  witness_join (by decide) (by decide) b51_55 b55_59

private theorem b59_60 : WitnessBin 42923374 44071334 4096 :=
  bin_of_check cert0059 (by decide +kernel)

private theorem b60_61 : WitnessBin 44071334 45215390 4100 :=
  bin_of_check cert0060 (by decide +kernel)

private theorem b59_61 : WitnessBin 42923374 45215390 8196 :=
  witness_join (by decide) (by decide) b59_60 b60_61

private theorem b61_62 : WitnessBin 45215390 46376750 4096 :=
  bin_of_check cert0061 (by decide +kernel)

private theorem b62_63 : WitnessBin 46376750 47554415 4096 :=
  bin_of_check cert0062 (by decide +kernel)

private theorem b61_63 : WitnessBin 45215390 47554415 8192 :=
  witness_join (by decide) (by decide) b61_62 b62_63

private theorem b59_63 : WitnessBin 42923374 47554415 16388 :=
  witness_join (by decide) (by decide) b59_61 b61_63

private theorem b63_64 : WitnessBin 47554415 48722750 4097 :=
  bin_of_check cert0063 (by decide +kernel)

private theorem b64_65 : WitnessBin 48722750 49900094 4096 :=
  bin_of_check cert0064 (by decide +kernel)

private theorem b63_65 : WitnessBin 47554415 49900094 8193 :=
  witness_join (by decide) (by decide) b63_64 b64_65

private theorem b65_66 : WitnessBin 49900094 51078950 4096 :=
  bin_of_check cert0065 (by decide +kernel)

private theorem b66_67 : WitnessBin 51078950 52272274 4101 :=
  bin_of_check cert0066 (by decide +kernel)

private theorem b67_68 : WitnessBin 52272274 53222399 3229 :=
  bin_of_check cert0067 (by decide +kernel)

private theorem b66_68 : WitnessBin 51078950 53222399 7330 :=
  witness_join (by decide) (by decide) b66_67 b67_68

private theorem b65_68 : WitnessBin 49900094 53222399 11426 :=
  witness_join (by decide) (by decide) b65_66 b66_68

private theorem b63_68 : WitnessBin 47554415 53222399 19619 :=
  witness_join (by decide) (by decide) b63_65 b65_68

private theorem b59_68 : WitnessBin 42923374 53222399 36007 :=
  witness_join (by decide) (by decide) b59_63 b63_68

private theorem b51_68 : WitnessBin 34005374 53222399 68782 :=
  witness_join (by decide) (by decide) b51_59 b59_68

private theorem b34_68 : WitnessBin 17367794 53222399 135961 :=
  witness_join (by decide) (by decide) b34_51 b51_68

private theorem b0_68 : WitnessBin 0 53222399 232963 :=
  witness_join (by decide) (by decide) b0_34 b34_68

private theorem b68_69 : WitnessBin 53222399 54414254 4096 :=
  bin_of_check cert0068 (by decide +kernel)

private theorem b69_70 : WitnessBin 54414254 55622038 4096 :=
  bin_of_check cert0069 (by decide +kernel)

private theorem b68_70 : WitnessBin 53222399 55622038 8192 :=
  witness_join (by decide) (by decide) b68_69 b69_70

private theorem b70_71 : WitnessBin 55622038 56843135 4097 :=
  bin_of_check cert0070 (by decide +kernel)

private theorem b71_72 : WitnessBin 56843135 58056830 4099 :=
  bin_of_check cert0071 (by decide +kernel)

private theorem b70_72 : WitnessBin 55622038 58056830 8196 :=
  witness_join (by decide) (by decide) b70_71 b71_72

private theorem b68_72 : WitnessBin 53222399 58056830 16388 :=
  witness_join (by decide) (by decide) b68_70 b70_72

private theorem b72_73 : WitnessBin 58056830 59274062 4096 :=
  bin_of_check cert0072 (by decide +kernel)

private theorem b73_74 : WitnessBin 59274062 60512290 4101 :=
  bin_of_check cert0073 (by decide +kernel)

private theorem b72_74 : WitnessBin 58056830 60512290 8197 :=
  witness_join (by decide) (by decide) b72_73 b73_74

private theorem b74_75 : WitnessBin 60512290 61746047 4096 :=
  bin_of_check cert0074 (by decide +kernel)

private theorem b75_76 : WitnessBin 61746047 62982143 4096 :=
  bin_of_check cert0075 (by decide +kernel)

private theorem b74_76 : WitnessBin 60512290 62982143 8192 :=
  witness_join (by decide) (by decide) b74_75 b75_76

private theorem b72_76 : WitnessBin 58056830 62982143 16389 :=
  witness_join (by decide) (by decide) b72_74 b74_76

private theorem b68_76 : WitnessBin 53222399 62982143 32777 :=
  witness_join (by decide) (by decide) b68_72 b72_76

private theorem b76_77 : WitnessBin 62982143 64242134 4096 :=
  bin_of_check cert0076 (by decide +kernel)

private theorem b77_78 : WitnessBin 64242134 65482370 4096 :=
  bin_of_check cert0077 (by decide +kernel)

private theorem b76_78 : WitnessBin 62982143 65482370 8192 :=
  witness_join (by decide) (by decide) b76_77 b77_78

private theorem b78_79 : WitnessBin 65482370 66745535 4096 :=
  bin_of_check cert0078 (by decide +kernel)

private theorem b79_80 : WitnessBin 66745535 68001170 4096 :=
  bin_of_check cert0079 (by decide +kernel)

private theorem b78_80 : WitnessBin 65482370 68001170 8192 :=
  witness_join (by decide) (by decide) b78_79 b79_80

private theorem b76_80 : WitnessBin 62982143 68001170 16384 :=
  witness_join (by decide) (by decide) b76_78 b78_80

private theorem b80_81 : WitnessBin 68001170 69269374 4096 :=
  bin_of_check cert0080 (by decide +kernel)

private theorem b81_82 : WitnessBin 69269374 70546310 4096 :=
  bin_of_check cert0081 (by decide +kernel)

private theorem b80_82 : WitnessBin 68001170 70546310 8192 :=
  witness_join (by decide) (by decide) b80_81 b81_82

private theorem b82_83 : WitnessBin 70546310 71817407 4096 :=
  bin_of_check cert0082 (by decide +kernel)

private theorem b83_84 : WitnessBin 71817407 73106735 4097 :=
  bin_of_check cert0083 (by decide +kernel)

private theorem b84_85 : WitnessBin 73106735 74399743 4096 :=
  bin_of_check cert0084 (by decide +kernel)

private theorem b83_85 : WitnessBin 71817407 74399743 8193 :=
  witness_join (by decide) (by decide) b83_84 b84_85

private theorem b82_85 : WitnessBin 70546310 74399743 12289 :=
  witness_join (by decide) (by decide) b82_83 b83_85

private theorem b80_85 : WitnessBin 68001170 74399743 20481 :=
  witness_join (by decide) (by decide) b80_82 b82_85

private theorem b76_85 : WitnessBin 62982143 74399743 36865 :=
  witness_join (by decide) (by decide) b76_80 b80_85

private theorem b68_85 : WitnessBin 53222399 74399743 69642 :=
  witness_join (by decide) (by decide) b68_76 b76_85

private theorem b85_86 : WitnessBin 74399743 75681874 4096 :=
  bin_of_check cert0085 (by decide +kernel)

private theorem b86_87 : WitnessBin 75681874 76982399 4097 :=
  bin_of_check cert0086 (by decide +kernel)

private theorem b85_87 : WitnessBin 74399743 76982399 8193 :=
  witness_join (by decide) (by decide) b85_86 b86_87

private theorem b87_88 : WitnessBin 76982399 78286070 4096 :=
  bin_of_check cert0087 (by decide +kernel)

private theorem b88_89 : WitnessBin 78286070 79592894 4096 :=
  bin_of_check cert0088 (by decide +kernel)

private theorem b87_89 : WitnessBin 76982399 79592894 8192 :=
  witness_join (by decide) (by decide) b87_88 b88_89

private theorem b85_89 : WitnessBin 74399743 79592894 16385 :=
  witness_join (by decide) (by decide) b85_87 b87_89

private theorem b89_90 : WitnessBin 79592894 80909119 4097 :=
  bin_of_check cert0089 (by decide +kernel)

private theorem b90_91 : WitnessBin 80909119 82229759 4096 :=
  bin_of_check cert0090 (by decide +kernel)

private theorem b89_91 : WitnessBin 79592894 82229759 8193 :=
  witness_join (by decide) (by decide) b89_90 b90_91

private theorem b91_92 : WitnessBin 82229759 83555327 4096 :=
  bin_of_check cert0091 (by decide +kernel)

private theorem b92_93 : WitnessBin 83555327 84870454 4096 :=
  bin_of_check cert0092 (by decide +kernel)

private theorem b91_93 : WitnessBin 82229759 84870454 8192 :=
  witness_join (by decide) (by decide) b91_92 b92_93

private theorem b89_93 : WitnessBin 79592894 84870454 16385 :=
  witness_join (by decide) (by decide) b89_91 b91_93

private theorem b85_93 : WitnessBin 74399743 84870454 32770 :=
  witness_join (by decide) (by decide) b85_89 b89_93

private theorem b93_94 : WitnessBin 84870454 86189774 4096 :=
  bin_of_check cert0093 (by decide +kernel)

private theorem b94_95 : WitnessBin 86189774 87542558 4096 :=
  bin_of_check cert0094 (by decide +kernel)

private theorem b93_95 : WitnessBin 84870454 87542558 8192 :=
  witness_join (by decide) (by decide) b93_94 b94_95

private theorem b95_96 : WitnessBin 87542558 88881407 4096 :=
  bin_of_check cert0095 (by decide +kernel)

private theorem b96_97 : WitnessBin 88881407 90229094 4097 :=
  bin_of_check cert0096 (by decide +kernel)

private theorem b95_97 : WitnessBin 87542558 90229094 8193 :=
  witness_join (by decide) (by decide) b95_96 b96_97

private theorem b93_97 : WitnessBin 84870454 90229094 16385 :=
  witness_join (by decide) (by decide) b93_95 b95_97

private theorem b97_98 : WitnessBin 90229094 91570258 4097 :=
  bin_of_check cert0097 (by decide +kernel)

private theorem b98_99 : WitnessBin 91570258 92933759 4097 :=
  bin_of_check cert0098 (by decide +kernel)

private theorem b97_99 : WitnessBin 90229094 92933759 8194 :=
  witness_join (by decide) (by decide) b97_98 b98_99

private theorem b99_100 : WitnessBin 92933759 94294342 4096 :=
  bin_of_check cert0099 (by decide +kernel)

private theorem b100_101 : WitnessBin 94294342 95647150 4096 :=
  bin_of_check cert0100 (by decide +kernel)

private theorem b101_102 : WitnessBin 95647150 97024850 4096 :=
  bin_of_check cert0101 (by decide +kernel)

private theorem b100_102 : WitnessBin 94294342 97024850 8192 :=
  witness_join (by decide) (by decide) b100_101 b101_102

private theorem b99_102 : WitnessBin 92933759 97024850 12288 :=
  witness_join (by decide) (by decide) b99_100 b100_102

private theorem b97_102 : WitnessBin 90229094 97024850 20482 :=
  witness_join (by decide) (by decide) b97_99 b99_102

private theorem b93_102 : WitnessBin 84870454 97024850 36867 :=
  witness_join (by decide) (by decide) b93_97 b97_102

private theorem b85_102 : WitnessBin 74399743 97024850 69637 :=
  witness_join (by decide) (by decide) b85_93 b93_102

private theorem b68_102 : WitnessBin 53222399 97024850 139279 :=
  witness_join (by decide) (by decide) b68_85 b85_102

private theorem b102_103 : WitnessBin 97024850 98388863 4096 :=
  bin_of_check cert0102 (by decide +kernel)

private theorem b103_104 : WitnessBin 98388863 99776654 4096 :=
  bin_of_check cert0103 (by decide +kernel)

private theorem b102_104 : WitnessBin 97024850 99776654 8192 :=
  witness_join (by decide) (by decide) b102_103 b103_104

private theorem b104_105 : WitnessBin 99776654 101149999 4097 :=
  bin_of_check cert0104 (by decide +kernel)

private theorem b105_106 : WitnessBin 101149999 102528542 4096 :=
  bin_of_check cert0105 (by decide +kernel)

private theorem b104_106 : WitnessBin 99776654 102528542 8193 :=
  witness_join (by decide) (by decide) b104_105 b105_106

private theorem b102_106 : WitnessBin 97024850 102528542 16385 :=
  witness_join (by decide) (by decide) b102_104 b104_106

private theorem b106_107 : WitnessBin 102528542 103926374 4096 :=
  bin_of_check cert0106 (by decide +kernel)

private theorem b107_108 : WitnessBin 103926374 105308719 4096 :=
  bin_of_check cert0107 (by decide +kernel)

private theorem b106_108 : WitnessBin 102528542 105308719 8192 :=
  witness_join (by decide) (by decide) b106_107 b107_108

private theorem b108_109 : WitnessBin 105308719 106714558 4096 :=
  bin_of_check cert0108 (by decide +kernel)

private theorem b109_110 : WitnessBin 106714558 108110078 4096 :=
  bin_of_check cert0109 (by decide +kernel)

private theorem b108_110 : WitnessBin 105308719 108110078 8192 :=
  witness_join (by decide) (by decide) b108_109 b109_110

private theorem b106_110 : WitnessBin 102528542 108110078 16384 :=
  witness_join (by decide) (by decide) b106_108 b108_110

private theorem b102_110 : WitnessBin 97024850 108110078 32769 :=
  witness_join (by decide) (by decide) b102_106 b106_110

private theorem b110_111 : WitnessBin 108110078 109511279 4096 :=
  bin_of_check cert0110 (by decide +kernel)

private theorem b111_112 : WitnessBin 109511279 110918399 4096 :=
  bin_of_check cert0111 (by decide +kernel)

private theorem b110_112 : WitnessBin 108110078 110918399 8192 :=
  witness_join (by decide) (by decide) b110_111 b111_112

private theorem b112_113 : WitnessBin 110918399 112343279 4098 :=
  bin_of_check cert0112 (by decide +kernel)

private theorem b113_114 : WitnessBin 112343279 113756390 4096 :=
  bin_of_check cert0113 (by decide +kernel)

private theorem b112_114 : WitnessBin 110918399 113756390 8194 :=
  witness_join (by decide) (by decide) b112_113 b113_114

private theorem b110_114 : WitnessBin 108110078 113756390 16386 :=
  witness_join (by decide) (by decide) b110_112 b112_114

private theorem b114_115 : WitnessBin 113756390 115171199 4099 :=
  bin_of_check cert0114 (by decide +kernel)

private theorem b115_116 : WitnessBin 115171199 116599295 4097 :=
  bin_of_check cert0115 (by decide +kernel)

private theorem b114_116 : WitnessBin 113756390 116599295 8196 :=
  witness_join (by decide) (by decide) b114_115 b115_116

private theorem b116_117 : WitnessBin 116599295 118027199 4097 :=
  bin_of_check cert0116 (by decide +kernel)

private theorem b117_118 : WitnessBin 118027199 119450239 4096 :=
  bin_of_check cert0117 (by decide +kernel)

private theorem b118_119 : WitnessBin 119450239 120903974 4096 :=
  bin_of_check cert0118 (by decide +kernel)

private theorem b117_119 : WitnessBin 118027199 120903974 8192 :=
  witness_join (by decide) (by decide) b117_118 b118_119

private theorem b116_119 : WitnessBin 116599295 120903974 12289 :=
  witness_join (by decide) (by decide) b116_117 b117_119

private theorem b114_119 : WitnessBin 113756390 120903974 20485 :=
  witness_join (by decide) (by decide) b114_116 b116_119

private theorem b110_119 : WitnessBin 108110078 120903974 36871 :=
  witness_join (by decide) (by decide) b110_114 b114_119

private theorem b102_119 : WitnessBin 97024850 120903974 69640 :=
  witness_join (by decide) (by decide) b102_110 b110_119

private theorem b119_120 : WitnessBin 120903974 122344078 4096 :=
  bin_of_check cert0119 (by decide +kernel)

private theorem b120_121 : WitnessBin 122344078 123771647 4096 :=
  bin_of_check cert0120 (by decide +kernel)

private theorem b119_121 : WitnessBin 120903974 123771647 8192 :=
  witness_join (by decide) (by decide) b119_120 b120_121

private theorem b121_122 : WitnessBin 123771647 125224838 4096 :=
  bin_of_check cert0121 (by decide +kernel)

private theorem b122_123 : WitnessBin 125224838 125798399 1582 :=
  bin_of_check cert0122 (by decide +kernel)

private theorem b121_123 : WitnessBin 123771647 125798399 5678 :=
  witness_join (by decide) (by decide) b121_122 b122_123

private theorem b119_123 : WitnessBin 120903974 125798399 13870 :=
  witness_join (by decide) (by decide) b119_121 b121_123

private theorem b123_124 : WitnessBin 125798399 127239254 4096 :=
  bin_of_check cert0123 (by decide +kernel)

private theorem b124_125 : WitnessBin 127239254 128687615 4097 :=
  bin_of_check cert0124 (by decide +kernel)

private theorem b123_125 : WitnessBin 125798399 128687615 8193 :=
  witness_join (by decide) (by decide) b123_124 b124_125

private theorem b125_126 : WitnessBin 128687615 130166719 4096 :=
  bin_of_check cert0125 (by decide +kernel)

private theorem b126_127 : WitnessBin 130166719 131621030 4097 :=
  bin_of_check cert0126 (by decide +kernel)

private theorem b127_128 : WitnessBin 131621030 133085650 4096 :=
  bin_of_check cert0127 (by decide +kernel)

private theorem b126_128 : WitnessBin 130166719 133085650 8193 :=
  witness_join (by decide) (by decide) b126_127 b127_128

private theorem b125_128 : WitnessBin 128687615 133085650 12289 :=
  witness_join (by decide) (by decide) b125_126 b126_128

private theorem b123_128 : WitnessBin 125798399 133085650 20482 :=
  witness_join (by decide) (by decide) b123_125 b125_128

private theorem b119_128 : WitnessBin 120903974 133085650 34352 :=
  witness_join (by decide) (by decide) b119_123 b123_128

private theorem b128_129 : WitnessBin 133085650 134557439 4096 :=
  bin_of_check cert0128 (by decide +kernel)

private theorem b129_130 : WitnessBin 134557439 136047554 4096 :=
  bin_of_check cert0129 (by decide +kernel)

private theorem b128_130 : WitnessBin 133085650 136047554 8192 :=
  witness_join (by decide) (by decide) b128_129 b129_130

private theorem b130_131 : WitnessBin 136047554 137516774 4097 :=
  bin_of_check cert0130 (by decide +kernel)

private theorem b131_132 : WitnessBin 137516774 139002614 4096 :=
  bin_of_check cert0131 (by decide +kernel)

private theorem b130_132 : WitnessBin 136047554 139002614 8193 :=
  witness_join (by decide) (by decide) b130_131 b131_132

private theorem b128_132 : WitnessBin 133085650 139002614 16385 :=
  witness_join (by decide) (by decide) b128_130 b130_132

private theorem b132_133 : WitnessBin 139002614 140488127 4096 :=
  bin_of_check cert0132 (by decide +kernel)

private theorem b133_134 : WitnessBin 140488127 141973439 4096 :=
  bin_of_check cert0133 (by decide +kernel)

private theorem b132_134 : WitnessBin 139002614 141973439 8192 :=
  witness_join (by decide) (by decide) b132_133 b133_134

private theorem b134_135 : WitnessBin 141973439 143455094 4096 :=
  bin_of_check cert0134 (by decide +kernel)

private theorem b135_136 : WitnessBin 143455094 144957503 4096 :=
  bin_of_check cert0135 (by decide +kernel)

private theorem b136_137 : WitnessBin 144957503 146474495 4096 :=
  bin_of_check cert0136 (by decide +kernel)

private theorem b135_137 : WitnessBin 143455094 146474495 8192 :=
  witness_join (by decide) (by decide) b135_136 b136_137

private theorem b134_137 : WitnessBin 141973439 146474495 12288 :=
  witness_join (by decide) (by decide) b134_135 b135_137

private theorem b132_137 : WitnessBin 139002614 146474495 20480 :=
  witness_join (by decide) (by decide) b132_134 b134_137

private theorem b128_137 : WitnessBin 133085650 146474495 36865 :=
  witness_join (by decide) (by decide) b128_132 b132_137

private theorem b119_137 : WitnessBin 120903974 146474495 71217 :=
  witness_join (by decide) (by decide) b119_128 b128_137

private theorem b102_137 : WitnessBin 97024850 146474495 140857 :=
  witness_join (by decide) (by decide) b102_119 b119_137

private theorem b68_137 : WitnessBin 53222399 146474495 280136 :=
  witness_join (by decide) (by decide) b68_102 b102_137

private theorem b0_137 : WitnessBin 0 146474495 513099 :=
  witness_join (by decide) (by decide) b0_68 b68_137

private theorem b137_138 : WitnessBin 146474495 146764799 794 :=
  bin_of_check cert0137 (by decide +kernel)

private theorem b138_139 : WitnessBin 146764799 148262399 4096 :=
  bin_of_check cert0138 (by decide +kernel)

private theorem b137_139 : WitnessBin 146474495 148262399 4890 :=
  witness_join (by decide) (by decide) b137_138 b138_139

private theorem b139_140 : WitnessBin 148262399 149760610 4099 :=
  bin_of_check cert0139 (by decide +kernel)

private theorem b140_141 : WitnessBin 149760610 151279534 4101 :=
  bin_of_check cert0140 (by decide +kernel)

private theorem b139_141 : WitnessBin 148262399 151279534 8200 :=
  witness_join (by decide) (by decide) b139_140 b140_141

private theorem b137_141 : WitnessBin 146474495 151279534 13090 :=
  witness_join (by decide) (by decide) b137_139 b139_141

private theorem b141_142 : WitnessBin 151279534 152794690 4096 :=
  bin_of_check cert0141 (by decide +kernel)

private theorem b142_143 : WitnessBin 152794690 154311254 4096 :=
  bin_of_check cert0142 (by decide +kernel)

private theorem b141_143 : WitnessBin 151279534 154311254 8192 :=
  witness_join (by decide) (by decide) b141_142 b142_143

private theorem b143_144 : WitnessBin 154311254 155819870 4096 :=
  bin_of_check cert0143 (by decide +kernel)

private theorem b144_145 : WitnessBin 155819870 157351039 4096 :=
  bin_of_check cert0144 (by decide +kernel)

private theorem b143_145 : WitnessBin 154311254 157351039 8192 :=
  witness_join (by decide) (by decide) b143_144 b144_145

private theorem b141_145 : WitnessBin 151279534 157351039 16384 :=
  witness_join (by decide) (by decide) b141_143 b143_145

private theorem b137_145 : WitnessBin 146474495 157351039 29474 :=
  witness_join (by decide) (by decide) b137_141 b141_145

private theorem b145_146 : WitnessBin 157351039 158881294 4096 :=
  bin_of_check cert0145 (by decide +kernel)

private theorem b146_147 : WitnessBin 158881294 160410367 4097 :=
  bin_of_check cert0146 (by decide +kernel)

private theorem b145_147 : WitnessBin 157351039 160410367 8193 :=
  witness_join (by decide) (by decide) b145_146 b146_147

private theorem b147_148 : WitnessBin 160410367 161945782 4096 :=
  bin_of_check cert0147 (by decide +kernel)

private theorem b148_149 : WitnessBin 161945782 163481714 4096 :=
  bin_of_check cert0148 (by decide +kernel)

private theorem b147_149 : WitnessBin 160410367 163481714 8192 :=
  witness_join (by decide) (by decide) b147_148 b148_149

private theorem b145_149 : WitnessBin 157351039 163481714 16385 :=
  witness_join (by decide) (by decide) b145_147 b147_149

private theorem b149_150 : WitnessBin 163481714 165028702 4096 :=
  bin_of_check cert0149 (by decide +kernel)

private theorem b150_151 : WitnessBin 165028702 166567999 4096 :=
  bin_of_check cert0150 (by decide +kernel)

private theorem b149_151 : WitnessBin 163481714 166567999 8192 :=
  witness_join (by decide) (by decide) b149_150 b150_151

private theorem b151_152 : WitnessBin 166567999 168109759 4096 :=
  bin_of_check cert0151 (by decide +kernel)

private theorem b152_153 : WitnessBin 168109759 169675775 4096 :=
  bin_of_check cert0152 (by decide +kernel)

private theorem b153_154 : WitnessBin 169675775 171226574 4101 :=
  bin_of_check cert0153 (by decide +kernel)

private theorem b152_154 : WitnessBin 168109759 171226574 8197 :=
  witness_join (by decide) (by decide) b152_153 b153_154

private theorem b151_154 : WitnessBin 166567999 171226574 12293 :=
  witness_join (by decide) (by decide) b151_152 b152_154

private theorem b149_154 : WitnessBin 163481714 171226574 20485 :=
  witness_join (by decide) (by decide) b149_151 b151_154

private theorem b145_154 : WitnessBin 157351039 171226574 36870 :=
  witness_join (by decide) (by decide) b145_149 b149_154

private theorem b137_154 : WitnessBin 146474495 171226574 66344 :=
  witness_join (by decide) (by decide) b137_145 b145_154

private theorem b154_155 : WitnessBin 171226574 172763519 4096 :=
  bin_of_check cert0154 (by decide +kernel)

private theorem b155_156 : WitnessBin 172763519 174330242 4096 :=
  bin_of_check cert0155 (by decide +kernel)

private theorem b154_156 : WitnessBin 171226574 174330242 8192 :=
  witness_join (by decide) (by decide) b154_155 b155_156

private theorem b156_157 : WitnessBin 174330242 175898974 4096 :=
  bin_of_check cert0156 (by decide +kernel)

private theorem b157_158 : WitnessBin 175898974 177470734 4096 :=
  bin_of_check cert0157 (by decide +kernel)

private theorem b156_158 : WitnessBin 174330242 177470734 8192 :=
  witness_join (by decide) (by decide) b156_157 b157_158

private theorem b154_158 : WitnessBin 171226574 177470734 16384 :=
  witness_join (by decide) (by decide) b154_156 b156_158

private theorem b158_159 : WitnessBin 177470734 179036402 4096 :=
  bin_of_check cert0158 (by decide +kernel)

private theorem b159_160 : WitnessBin 179036402 180600454 4097 :=
  bin_of_check cert0159 (by decide +kernel)

private theorem b158_160 : WitnessBin 177470734 180600454 8193 :=
  witness_join (by decide) (by decide) b158_159 b159_160

private theorem b160_161 : WitnessBin 180600454 182191778 4096 :=
  bin_of_check cert0160 (by decide +kernel)

private theorem b161_162 : WitnessBin 182191778 183763670 4096 :=
  bin_of_check cert0161 (by decide +kernel)

private theorem b160_162 : WitnessBin 180600454 183763670 8192 :=
  witness_join (by decide) (by decide) b160_161 b161_162

private theorem b158_162 : WitnessBin 177470734 183763670 16385 :=
  witness_join (by decide) (by decide) b158_160 b160_162

private theorem b154_162 : WitnessBin 171226574 183763670 32769 :=
  witness_join (by decide) (by decide) b154_158 b158_162

private theorem b162_163 : WitnessBin 183763670 185340994 4096 :=
  bin_of_check cert0162 (by decide +kernel)

private theorem b163_164 : WitnessBin 185340994 186927103 4096 :=
  bin_of_check cert0163 (by decide +kernel)

private theorem b162_164 : WitnessBin 183763670 186927103 8192 :=
  witness_join (by decide) (by decide) b162_163 b163_164

private theorem b164_165 : WitnessBin 186927103 188497919 4096 :=
  bin_of_check cert0164 (by decide +kernel)

private theorem b165_166 : WitnessBin 188497919 190098094 4096 :=
  bin_of_check cert0165 (by decide +kernel)

private theorem b164_166 : WitnessBin 186927103 190098094 8192 :=
  witness_join (by decide) (by decide) b164_165 b165_166

private theorem b162_166 : WitnessBin 183763670 190098094 16384 :=
  witness_join (by decide) (by decide) b162_164 b164_166

private theorem b166_167 : WitnessBin 190098094 191707874 4097 :=
  bin_of_check cert0166 (by decide +kernel)

private theorem b167_168 : WitnessBin 191707874 193305062 4096 :=
  bin_of_check cert0167 (by decide +kernel)

private theorem b166_168 : WitnessBin 190098094 193305062 8193 :=
  witness_join (by decide) (by decide) b166_167 b167_168

private theorem b168_169 : WitnessBin 193305062 194901470 4096 :=
  bin_of_check cert0168 (by decide +kernel)

private theorem b169_170 : WitnessBin 194901470 196499510 4096 :=
  bin_of_check cert0169 (by decide +kernel)

private theorem b170_171 : WitnessBin 196499510 198112319 4096 :=
  bin_of_check cert0170 (by decide +kernel)

private theorem b169_171 : WitnessBin 194901470 198112319 8192 :=
  witness_join (by decide) (by decide) b169_170 b170_171

private theorem b168_171 : WitnessBin 193305062 198112319 12288 :=
  witness_join (by decide) (by decide) b168_169 b169_171

private theorem b166_171 : WitnessBin 190098094 198112319 20481 :=
  witness_join (by decide) (by decide) b166_168 b168_171

private theorem b162_171 : WitnessBin 183763670 198112319 36865 :=
  witness_join (by decide) (by decide) b162_166 b166_171

private theorem b154_171 : WitnessBin 171226574 198112319 69634 :=
  witness_join (by decide) (by decide) b154_162 b162_171

private theorem b137_171 : WitnessBin 146474495 198112319 135978 :=
  witness_join (by decide) (by decide) b137_154 b154_171

private theorem b171_172 : WitnessBin 198112319 199713407 4096 :=
  bin_of_check cert0171 (by decide +kernel)

private theorem b172_173 : WitnessBin 199713407 201332207 4098 :=
  bin_of_check cert0172 (by decide +kernel)

private theorem b171_173 : WitnessBin 198112319 201332207 8194 :=
  witness_join (by decide) (by decide) b171_172 b172_173

private theorem b173_174 : WitnessBin 201332207 202943935 4096 :=
  bin_of_check cert0173 (by decide +kernel)

private theorem b174_175 : WitnessBin 202943935 204561010 4097 :=
  bin_of_check cert0174 (by decide +kernel)

private theorem b173_175 : WitnessBin 201332207 204561010 8193 :=
  witness_join (by decide) (by decide) b173_174 b174_175

private theorem b171_175 : WitnessBin 198112319 204561010 16387 :=
  witness_join (by decide) (by decide) b171_173 b173_175

private theorem b175_176 : WitnessBin 204561010 206174414 4096 :=
  bin_of_check cert0175 (by decide +kernel)

private theorem b176_177 : WitnessBin 206174414 207796994 4096 :=
  bin_of_check cert0176 (by decide +kernel)

private theorem b175_177 : WitnessBin 204561010 207796994 8192 :=
  witness_join (by decide) (by decide) b175_176 b176_177

private theorem b177_178 : WitnessBin 207796994 209428694 4096 :=
  bin_of_check cert0177 (by decide +kernel)

private theorem b178_179 : WitnessBin 209428694 211059494 4096 :=
  bin_of_check cert0178 (by decide +kernel)

private theorem b177_179 : WitnessBin 207796994 211059494 8192 :=
  witness_join (by decide) (by decide) b177_178 b178_179

private theorem b175_179 : WitnessBin 204561010 211059494 16384 :=
  witness_join (by decide) (by decide) b175_177 b177_179

private theorem b171_179 : WitnessBin 198112319 211059494 32771 :=
  witness_join (by decide) (by decide) b171_175 b175_179

private theorem b179_180 : WitnessBin 211059494 212692094 4096 :=
  bin_of_check cert0179 (by decide +kernel)

private theorem b180_181 : WitnessBin 212692094 214315199 4096 :=
  bin_of_check cert0180 (by decide +kernel)

private theorem b179_181 : WitnessBin 211059494 214315199 8192 :=
  witness_join (by decide) (by decide) b179_180 b180_181

private theorem b181_182 : WitnessBin 214315199 215953954 4097 :=
  bin_of_check cert0181 (by decide +kernel)

private theorem b182_183 : WitnessBin 215953954 217589714 4096 :=
  bin_of_check cert0182 (by decide +kernel)

private theorem b181_183 : WitnessBin 214315199 217589714 8193 :=
  witness_join (by decide) (by decide) b181_182 b182_183

private theorem b179_183 : WitnessBin 211059494 217589714 16385 :=
  witness_join (by decide) (by decide) b179_181 b181_183

private theorem b183_184 : WitnessBin 217589714 219225599 4096 :=
  bin_of_check cert0183 (by decide +kernel)

private theorem b184_185 : WitnessBin 219225599 220889087 4096 :=
  bin_of_check cert0184 (by decide +kernel)

private theorem b183_185 : WitnessBin 217589714 220889087 8192 :=
  witness_join (by decide) (by decide) b183_184 b184_185

private theorem b185_186 : WitnessBin 220889087 222534674 4096 :=
  bin_of_check cert0185 (by decide +kernel)

private theorem b186_187 : WitnessBin 222534674 224162815 4096 :=
  bin_of_check cert0186 (by decide +kernel)

private theorem b187_188 : WitnessBin 224162815 225842434 4096 :=
  bin_of_check cert0187 (by decide +kernel)

private theorem b186_188 : WitnessBin 222534674 225842434 8192 :=
  witness_join (by decide) (by decide) b186_187 b187_188

private theorem b185_188 : WitnessBin 220889087 225842434 12288 :=
  witness_join (by decide) (by decide) b185_186 b186_188

private theorem b183_188 : WitnessBin 217589714 225842434 20480 :=
  witness_join (by decide) (by decide) b183_185 b185_188

private theorem b179_188 : WitnessBin 211059494 225842434 36865 :=
  witness_join (by decide) (by decide) b179_183 b183_188

private theorem b171_188 : WitnessBin 198112319 225842434 69636 :=
  witness_join (by decide) (by decide) b171_179 b179_188

private theorem b188_189 : WitnessBin 225842434 226195199 860 :=
  bin_of_check cert0188 (by decide +kernel)

private theorem b189_190 : WitnessBin 226195199 227835119 4098 :=
  bin_of_check cert0189 (by decide +kernel)

private theorem b188_190 : WitnessBin 225842434 227835119 4958 :=
  witness_join (by decide) (by decide) b188_189 b189_190

private theorem b190_191 : WitnessBin 227835119 229508159 4096 :=
  bin_of_check cert0190 (by decide +kernel)

private theorem b191_192 : WitnessBin 229508159 230630399 2775 :=
  bin_of_check cert0191 (by decide +kernel)

private theorem b190_192 : WitnessBin 227835119 230630399 6871 :=
  witness_join (by decide) (by decide) b190_191 b191_192

private theorem b188_192 : WitnessBin 225842434 230630399 11829 :=
  witness_join (by decide) (by decide) b188_190 b190_192

private theorem b192_193 : WitnessBin 230630399 232281839 4098 :=
  bin_of_check cert0192 (by decide +kernel)

private theorem b193_194 : WitnessBin 232281839 233964098 4096 :=
  bin_of_check cert0193 (by decide +kernel)

private theorem b192_194 : WitnessBin 230630399 233964098 8194 :=
  witness_join (by decide) (by decide) b192_193 b193_194

private theorem b194_195 : WitnessBin 233964098 235629295 4096 :=
  bin_of_check cert0194 (by decide +kernel)

private theorem b195_196 : WitnessBin 235629295 237309119 4099 :=
  bin_of_check cert0195 (by decide +kernel)

private theorem b194_196 : WitnessBin 233964098 237309119 8195 :=
  witness_join (by decide) (by decide) b194_195 b195_196

private theorem b192_196 : WitnessBin 230630399 237309119 16389 :=
  witness_join (by decide) (by decide) b192_194 b194_196

private theorem b188_196 : WitnessBin 225842434 237309119 28218 :=
  witness_join (by decide) (by decide) b188_192 b192_196

private theorem b196_197 : WitnessBin 237309119 238971302 4098 :=
  bin_of_check cert0196 (by decide +kernel)

private theorem b197_198 : WitnessBin 238971302 240647294 4096 :=
  bin_of_check cert0197 (by decide +kernel)

private theorem b196_198 : WitnessBin 237309119 240647294 8194 :=
  witness_join (by decide) (by decide) b196_197 b197_198

private theorem b198_199 : WitnessBin 240647294 242331647 4097 :=
  bin_of_check cert0198 (by decide +kernel)

private theorem b199_200 : WitnessBin 242331647 244011074 4099 :=
  bin_of_check cert0199 (by decide +kernel)

private theorem b198_200 : WitnessBin 240647294 244011074 8196 :=
  witness_join (by decide) (by decide) b198_199 b199_200

private theorem b196_200 : WitnessBin 237309119 244011074 16390 :=
  witness_join (by decide) (by decide) b196_198 b198_200

private theorem b200_201 : WitnessBin 244011074 245697542 4096 :=
  bin_of_check cert0200 (by decide +kernel)

private theorem b201_202 : WitnessBin 245697542 247389794 4096 :=
  bin_of_check cert0201 (by decide +kernel)

private theorem b200_202 : WitnessBin 244011074 247389794 8192 :=
  witness_join (by decide) (by decide) b200_201 b201_202

private theorem b202_203 : WitnessBin 247389794 249073967 4097 :=
  bin_of_check cert0202 (by decide +kernel)

private theorem b203_204 : WitnessBin 249073967 250773190 4096 :=
  bin_of_check cert0203 (by decide +kernel)

private theorem b204_205 : WitnessBin 250773190 252470438 4096 :=
  bin_of_check cert0204 (by decide +kernel)

private theorem b203_205 : WitnessBin 249073967 252470438 8192 :=
  witness_join (by decide) (by decide) b203_204 b204_205

private theorem b202_205 : WitnessBin 247389794 252470438 12289 :=
  witness_join (by decide) (by decide) b202_203 b203_205

private theorem b200_205 : WitnessBin 244011074 252470438 20481 :=
  witness_join (by decide) (by decide) b200_202 b202_205

private theorem b196_205 : WitnessBin 237309119 252470438 36871 :=
  witness_join (by decide) (by decide) b196_200 b200_205

private theorem b188_205 : WitnessBin 225842434 252470438 65089 :=
  witness_join (by decide) (by decide) b188_196 b196_205

private theorem b171_205 : WitnessBin 198112319 252470438 134725 :=
  witness_join (by decide) (by decide) b171_188 b188_205

private theorem b137_205 : WitnessBin 146474495 252470438 270703 :=
  witness_join (by decide) (by decide) b137_171 b171_205

private theorem b205_206 : WitnessBin 252470438 254182214 4101 :=
  bin_of_check cert0205 (by decide +kernel)

private theorem b206_207 : WitnessBin 254182214 255869522 4096 :=
  bin_of_check cert0206 (by decide +kernel)

private theorem b205_207 : WitnessBin 252470438 255869522 8197 :=
  witness_join (by decide) (by decide) b205_206 b206_207

private theorem b207_208 : WitnessBin 255869522 257580223 4096 :=
  bin_of_check cert0207 (by decide +kernel)

private theorem b208_209 : WitnessBin 257580223 259269247 4098 :=
  bin_of_check cert0208 (by decide +kernel)

private theorem b207_209 : WitnessBin 255869522 259269247 8194 :=
  witness_join (by decide) (by decide) b207_208 b208_209

private theorem b205_209 : WitnessBin 252470438 259269247 16391 :=
  witness_join (by decide) (by decide) b205_207 b207_209

private theorem b209_210 : WitnessBin 259269247 260992822 4096 :=
  bin_of_check cert0209 (by decide +kernel)

private theorem b210_211 : WitnessBin 260992822 262694110 4096 :=
  bin_of_check cert0210 (by decide +kernel)

private theorem b209_211 : WitnessBin 259269247 262694110 8192 :=
  witness_join (by decide) (by decide) b209_210 b210_211

private theorem b211_212 : WitnessBin 262694110 264387518 4098 :=
  bin_of_check cert0211 (by decide +kernel)

private theorem b212_213 : WitnessBin 264387518 266134238 4096 :=
  bin_of_check cert0212 (by decide +kernel)

private theorem b211_213 : WitnessBin 262694110 266134238 8194 :=
  witness_join (by decide) (by decide) b211_212 b212_213

private theorem b209_213 : WitnessBin 259269247 266134238 16386 :=
  witness_join (by decide) (by decide) b209_211 b211_213

private theorem b205_213 : WitnessBin 252470438 266134238 32777 :=
  witness_join (by decide) (by decide) b205_209 b209_213

private theorem b213_214 : WitnessBin 266134238 267865198 4096 :=
  bin_of_check cert0213 (by decide +kernel)

private theorem b214_215 : WitnessBin 267865198 269566703 4096 :=
  bin_of_check cert0214 (by decide +kernel)

private theorem b213_215 : WitnessBin 266134238 269566703 8192 :=
  witness_join (by decide) (by decide) b213_214 b214_215

private theorem b215_216 : WitnessBin 269566703 271308062 4096 :=
  bin_of_check cert0215 (by decide +kernel)

private theorem b216_217 : WitnessBin 271308062 273010175 4097 :=
  bin_of_check cert0216 (by decide +kernel)

private theorem b215_217 : WitnessBin 269566703 273010175 8193 :=
  witness_join (by decide) (by decide) b215_216 b216_217

private theorem b213_217 : WitnessBin 266134238 273010175 16385 :=
  witness_join (by decide) (by decide) b213_215 b215_217

private theorem b217_218 : WitnessBin 273010175 274748342 4100 :=
  bin_of_check cert0217 (by decide +kernel)

private theorem b218_219 : WitnessBin 274748342 276479807 4097 :=
  bin_of_check cert0218 (by decide +kernel)

private theorem b217_219 : WitnessBin 273010175 276479807 8197 :=
  witness_join (by decide) (by decide) b217_218 b218_219

private theorem b219_220 : WitnessBin 276479807 278221103 4100 :=
  bin_of_check cert0219 (by decide +kernel)

private theorem b220_221 : WitnessBin 278221103 279941759 4096 :=
  bin_of_check cert0220 (by decide +kernel)

private theorem b221_222 : WitnessBin 279941759 281696534 4097 :=
  bin_of_check cert0221 (by decide +kernel)

private theorem b220_222 : WitnessBin 278221103 281696534 8193 :=
  witness_join (by decide) (by decide) b220_221 b221_222

private theorem b219_222 : WitnessBin 276479807 281696534 12293 :=
  witness_join (by decide) (by decide) b219_220 b220_222

private theorem b217_222 : WitnessBin 273010175 281696534 20490 :=
  witness_join (by decide) (by decide) b217_219 b219_222

private theorem b213_222 : WitnessBin 266134238 281696534 36875 :=
  witness_join (by decide) (by decide) b213_217 b217_222

private theorem b205_222 : WitnessBin 252470438 281696534 69652 :=
  witness_join (by decide) (by decide) b205_213 b213_222

private theorem b222_223 : WitnessBin 281696534 283437710 4096 :=
  bin_of_check cert0222 (by decide +kernel)

private theorem b223_224 : WitnessBin 283437710 285172382 4096 :=
  bin_of_check cert0223 (by decide +kernel)

private theorem b222_224 : WitnessBin 281696534 285172382 8192 :=
  witness_join (by decide) (by decide) b222_223 b223_224

private theorem b224_225 : WitnessBin 285172382 286916174 4096 :=
  bin_of_check cert0224 (by decide +kernel)

private theorem b225_226 : WitnessBin 286916174 288687662 4097 :=
  bin_of_check cert0225 (by decide +kernel)

private theorem b224_226 : WitnessBin 285172382 288687662 8193 :=
  witness_join (by decide) (by decide) b224_225 b225_226

private theorem b222_226 : WitnessBin 281696534 288687662 16385 :=
  witness_join (by decide) (by decide) b222_224 b224_226

private theorem b226_227 : WitnessBin 288687662 290417135 4096 :=
  bin_of_check cert0226 (by decide +kernel)

private theorem b227_228 : WitnessBin 290417135 292152959 4096 :=
  bin_of_check cert0227 (by decide +kernel)

private theorem b226_228 : WitnessBin 288687662 292152959 8192 :=
  witness_join (by decide) (by decide) b226_227 b227_228

private theorem b228_229 : WitnessBin 292152959 293933878 4109 :=
  bin_of_check cert0228 (by decide +kernel)

private theorem b229_230 : WitnessBin 293933878 295696790 4096 :=
  bin_of_check cert0229 (by decide +kernel)

private theorem b228_230 : WitnessBin 292152959 295696790 8205 :=
  witness_join (by decide) (by decide) b228_229 b229_230

private theorem b226_230 : WitnessBin 288687662 295696790 16397 :=
  witness_join (by decide) (by decide) b226_228 b228_230

private theorem b222_230 : WitnessBin 281696534 295696790 32782 :=
  witness_join (by decide) (by decide) b222_226 b226_230

private theorem b230_231 : WitnessBin 295696790 297463999 4096 :=
  bin_of_check cert0230 (by decide +kernel)

private theorem b231_232 : WitnessBin 297463999 299194559 4096 :=
  bin_of_check cert0231 (by decide +kernel)

private theorem b230_232 : WitnessBin 295696790 299194559 8192 :=
  witness_join (by decide) (by decide) b230_231 b231_232

private theorem b232_233 : WitnessBin 299194559 300975394 4097 :=
  bin_of_check cert0232 (by decide +kernel)

private theorem b233_234 : WitnessBin 300975394 302744870 4096 :=
  bin_of_check cert0233 (by decide +kernel)

private theorem b232_234 : WitnessBin 299194559 302744870 8193 :=
  witness_join (by decide) (by decide) b232_233 b233_234

private theorem b230_234 : WitnessBin 295696790 302744870 16385 :=
  witness_join (by decide) (by decide) b230_232 b232_234

private theorem b234_235 : WitnessBin 302744870 304511615 4096 :=
  bin_of_check cert0234 (by decide +kernel)

private theorem b235_236 : WitnessBin 304511615 306292678 4096 :=
  bin_of_check cert0235 (by decide +kernel)

private theorem b234_236 : WitnessBin 302744870 306292678 8192 :=
  witness_join (by decide) (by decide) b234_235 b235_236

private theorem b236_237 : WitnessBin 306292678 308057903 4098 :=
  bin_of_check cert0236 (by decide +kernel)

private theorem b237_238 : WitnessBin 308057903 309828518 4096 :=
  bin_of_check cert0237 (by decide +kernel)

private theorem b238_239 : WitnessBin 309828518 311607599 4096 :=
  bin_of_check cert0238 (by decide +kernel)

private theorem b237_239 : WitnessBin 308057903 311607599 8192 :=
  witness_join (by decide) (by decide) b237_238 b238_239

private theorem b236_239 : WitnessBin 306292678 311607599 12290 :=
  witness_join (by decide) (by decide) b236_237 b237_239

private theorem b234_239 : WitnessBin 302744870 311607599 20482 :=
  witness_join (by decide) (by decide) b234_236 b236_239

private theorem b230_239 : WitnessBin 295696790 311607599 36867 :=
  witness_join (by decide) (by decide) b230_234 b234_239

private theorem b222_239 : WitnessBin 281696534 311607599 69649 :=
  witness_join (by decide) (by decide) b222_230 b230_239

private theorem b205_239 : WitnessBin 252470438 311607599 139301 :=
  witness_join (by decide) (by decide) b205_222 b222_239

private theorem b239_240 : WitnessBin 311607599 313388479 4096 :=
  bin_of_check cert0239 (by decide +kernel)

private theorem b240_241 : WitnessBin 313388479 315184639 4097 :=
  bin_of_check cert0240 (by decide +kernel)

private theorem b239_241 : WitnessBin 311607599 315184639 8193 :=
  witness_join (by decide) (by decide) b239_240 b240_241

private theorem b241_242 : WitnessBin 315184639 316956194 4096 :=
  bin_of_check cert0241 (by decide +kernel)

private theorem b242_243 : WitnessBin 316956194 318731350 4096 :=
  bin_of_check cert0242 (by decide +kernel)

private theorem b241_243 : WitnessBin 315184639 318731350 8192 :=
  witness_join (by decide) (by decide) b241_242 b242_243

private theorem b239_243 : WitnessBin 311607599 318731350 16385 :=
  witness_join (by decide) (by decide) b239_241 b241_243

private theorem b243_244 : WitnessBin 318731350 320545910 4096 :=
  bin_of_check cert0243 (by decide +kernel)

private theorem b244_245 : WitnessBin 320545910 322325134 4096 :=
  bin_of_check cert0244 (by decide +kernel)

private theorem b243_245 : WitnessBin 318731350 322325134 8192 :=
  witness_join (by decide) (by decide) b243_244 b244_245

private theorem b245_246 : WitnessBin 322325134 324124514 4099 :=
  bin_of_check cert0245 (by decide +kernel)

private theorem b246_247 : WitnessBin 324124514 325913462 4096 :=
  bin_of_check cert0246 (by decide +kernel)

private theorem b245_247 : WitnessBin 322325134 325913462 8195 :=
  witness_join (by decide) (by decide) b245_246 b246_247

private theorem b243_247 : WitnessBin 318731350 325913462 16387 :=
  witness_join (by decide) (by decide) b243_245 b245_247

private theorem b239_247 : WitnessBin 311607599 325913462 32772 :=
  witness_join (by decide) (by decide) b239_243 b243_247

private theorem b247_248 : WitnessBin 325913462 327727574 4098 :=
  bin_of_check cert0247 (by decide +kernel)

private theorem b248_249 : WitnessBin 327727574 329504383 4096 :=
  bin_of_check cert0248 (by decide +kernel)

private theorem b247_249 : WitnessBin 325913462 329504383 8194 :=
  witness_join (by decide) (by decide) b247_248 b248_249

private theorem b249_250 : WitnessBin 329504383 331326358 4096 :=
  bin_of_check cert0249 (by decide +kernel)

private theorem b250_251 : WitnessBin 331326358 333120959 4097 :=
  bin_of_check cert0250 (by decide +kernel)

private theorem b249_251 : WitnessBin 329504383 333120959 8193 :=
  witness_join (by decide) (by decide) b249_250 b250_251

private theorem b247_251 : WitnessBin 325913462 333120959 16387 :=
  witness_join (by decide) (by decide) b247_249 b249_251

private theorem b251_252 : WitnessBin 333120959 334924399 4096 :=
  bin_of_check cert0251 (by decide +kernel)

private theorem b252_253 : WitnessBin 334924399 336747455 4096 :=
  bin_of_check cert0252 (by decide +kernel)

private theorem b251_253 : WitnessBin 333120959 336747455 8192 :=
  witness_join (by decide) (by decide) b251_252 b252_253

private theorem b253_254 : WitnessBin 336747455 338545870 4096 :=
  bin_of_check cert0253 (by decide +kernel)

private theorem b254_255 : WitnessBin 338545870 340379090 4096 :=
  bin_of_check cert0254 (by decide +kernel)

private theorem b255_256 : WitnessBin 340379090 342180719 4097 :=
  bin_of_check cert0255 (by decide +kernel)

private theorem b254_256 : WitnessBin 338545870 342180719 8193 :=
  witness_join (by decide) (by decide) b254_255 b255_256

private theorem b253_256 : WitnessBin 336747455 342180719 12289 :=
  witness_join (by decide) (by decide) b253_254 b254_256

private theorem b251_256 : WitnessBin 333120959 342180719 20481 :=
  witness_join (by decide) (by decide) b251_253 b253_256

private theorem b247_256 : WitnessBin 325913462 342180719 36868 :=
  witness_join (by decide) (by decide) b247_251 b251_256

private theorem b239_256 : WitnessBin 311607599 342180719 69640 :=
  witness_join (by decide) (by decide) b239_247 b247_256

private theorem b256_257 : WitnessBin 342180719 344001230 4096 :=
  bin_of_check cert0256 (by decide +kernel)

private theorem b257_258 : WitnessBin 344001230 345824870 4096 :=
  bin_of_check cert0257 (by decide +kernel)

private theorem b256_258 : WitnessBin 342180719 345824870 8192 :=
  witness_join (by decide) (by decide) b256_257 b257_258

private theorem b258_259 : WitnessBin 345824870 347645374 4096 :=
  bin_of_check cert0258 (by decide +kernel)

private theorem b259_260 : WitnessBin 347645374 349491830 4096 :=
  bin_of_check cert0259 (by decide +kernel)

private theorem b258_260 : WitnessBin 345824870 349491830 8192 :=
  witness_join (by decide) (by decide) b258_259 b259_260

private theorem b256_260 : WitnessBin 342180719 349491830 16384 :=
  witness_join (by decide) (by decide) b256_258 b258_260

private theorem b260_261 : WitnessBin 349491830 351298303 4096 :=
  bin_of_check cert0260 (by decide +kernel)

private theorem b261_262 : WitnessBin 351298303 353122559 4096 :=
  bin_of_check cert0261 (by decide +kernel)

private theorem b260_262 : WitnessBin 349491830 353122559 8192 :=
  witness_join (by decide) (by decide) b260_261 b261_262

private theorem b262_263 : WitnessBin 353122559 354963410 4096 :=
  bin_of_check cert0262 (by decide +kernel)

private theorem b263_264 : WitnessBin 354963410 356805182 4096 :=
  bin_of_check cert0263 (by decide +kernel)

private theorem b264_265 : WitnessBin 356805182 358638110 4097 :=
  bin_of_check cert0264 (by decide +kernel)

private theorem b263_265 : WitnessBin 354963410 358638110 8193 :=
  witness_join (by decide) (by decide) b263_264 b264_265

private theorem b262_265 : WitnessBin 353122559 358638110 12289 :=
  witness_join (by decide) (by decide) b262_263 b263_265

private theorem b260_265 : WitnessBin 349491830 358638110 20481 :=
  witness_join (by decide) (by decide) b260_262 b262_265

private theorem b256_265 : WitnessBin 342180719 358638110 36865 :=
  witness_join (by decide) (by decide) b256_260 b260_265

private theorem b265_266 : WitnessBin 358638110 360476927 4096 :=
  bin_of_check cert0265 (by decide +kernel)

private theorem b266_267 : WitnessBin 360476927 362305775 4096 :=
  bin_of_check cert0266 (by decide +kernel)

private theorem b265_267 : WitnessBin 358638110 362305775 8192 :=
  witness_join (by decide) (by decide) b265_266 b266_267

private theorem b267_268 : WitnessBin 362305775 364167167 4096 :=
  bin_of_check cert0267 (by decide +kernel)

private theorem b268_269 : WitnessBin 364167167 365998399 4098 :=
  bin_of_check cert0268 (by decide +kernel)

private theorem b267_269 : WitnessBin 362305775 365998399 8194 :=
  witness_join (by decide) (by decide) b267_268 b268_269

private theorem b265_269 : WitnessBin 358638110 365998399 16386 :=
  witness_join (by decide) (by decide) b265_267 b267_269

private theorem b269_270 : WitnessBin 365998399 367835903 4096 :=
  bin_of_check cert0269 (by decide +kernel)

private theorem b270_271 : WitnessBin 367835903 369694079 4096 :=
  bin_of_check cert0270 (by decide +kernel)

private theorem b269_271 : WitnessBin 365998399 369694079 8192 :=
  witness_join (by decide) (by decide) b269_270 b270_271

private theorem b271_272 : WitnessBin 369694079 371548799 4096 :=
  bin_of_check cert0271 (by decide +kernel)

private theorem b272_273 : WitnessBin 371548799 372556799 2195 :=
  bin_of_check cert0272 (by decide +kernel)

private theorem b273_274 : WitnessBin 372556799 372556800 55 :=
  bin_of_check cert0273 (by decide +kernel)

private theorem b272_274 : WitnessBin 371548799 372556800 2250 :=
  witness_join (by decide) (by decide) b272_273 b273_274

private theorem b271_274 : WitnessBin 369694079 372556800 6346 :=
  witness_join (by decide) (by decide) b271_272 b272_274

private theorem b269_274 : WitnessBin 365998399 372556800 14538 :=
  witness_join (by decide) (by decide) b269_271 b271_274

private theorem b265_274 : WitnessBin 358638110 372556800 30924 :=
  witness_join (by decide) (by decide) b265_269 b269_274

private theorem b256_274 : WitnessBin 342180719 372556800 67789 :=
  witness_join (by decide) (by decide) b256_265 b265_274

private theorem b239_274 : WitnessBin 311607599 372556800 137429 :=
  witness_join (by decide) (by decide) b239_256 b256_274

private theorem b205_274 : WitnessBin 252470438 372556800 276730 :=
  witness_join (by decide) (by decide) b205_239 b239_274

private theorem b137_274 : WitnessBin 146474495 372556800 547433 :=
  witness_join (by decide) (by decide) b137_205 b205_274

private theorem b0_274 : WitnessBin 0 372556800 1060532 :=
  witness_join (by decide) (by decide) b0_137 b137_274

theorem certificate_witnesses : WitnessBin 0 372556800 1060532 := b0_274

theorem record_upper (A : ℕ) (hA : A ≤ limit) : areas.count A ≤ recordCap A := by
  obtain ⟨codes, hlen, hnd, hbounds, hcap⟩ := certificate_witnesses
  exact (domain_complete codes hnd (fun c hc => (hbounds c hc).2)
    (hlen.trans certified_domain_size.symm) hA).trans (hcap A)

#print axioms TriangleRecords.record_upper

end TriangleRecords

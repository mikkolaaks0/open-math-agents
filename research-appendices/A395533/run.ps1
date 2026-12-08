param([long]$Stop, [int]$Workers = 4, [int]$Verify = 50000)
$ErrorActionPreference = 'Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'PairScan.cs') -CompilerOptions /optimize
[PairScan]::Run($Stop, $Workers, $Verify)
